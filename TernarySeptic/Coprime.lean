import TernarySeptic.FiniteBase
import TernarySeptic.Lines
import TernarySeptic.Lifting

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace TernarySeptic

open MvPolynomial Module UniqueFactorizationMonoid

private theorem degree_pos_prime {f : Polynomial} (hf : Prime f) : 0 < f.totalDegree := by
  by_contra! h
  have hc : f = C (f.coeff 0) := totalDegree_eq_zero_iff_eq_C.mp (by omega)
  have h0 : f.coeff 0 ≠ 0 := fun h => hf.ne_zero (hc.trans (by rw [h, map_zero]))
  exact hf.not_unit (isUnit_iff_eq_C_of_isReduced.mpr ⟨_, isUnit_iff_ne_zero.mpr h0, hc⟩)

/-- At least one line through a prescribed point avoids any given component. -/
theorem exists_line_not_dvd {f : Polynomial} (hf : Prime f) (p : Fin 3 → ℂ) :
    ∃ L : Polynomial, L.IsHomogeneous 1 ∧ eval p L = 0 ∧ ¬ f ∣ L := by
  by_contra h
  let K := LinearMap.ker (pointEval 1 p)
  let M : K →ₗ[ℂ] Polynomial :=
    (homogeneousSubmodule (Fin 3) ℂ 1).subtype.comp K.subtype
  have hi : Function.Injective M :=
    fun _ _ he => Subtype.ext (Subtype.ext he)
  have hle : (LinearMap.range M) ≤ Submodule.span ℂ {f} := by
    rintro _ ⟨D, rfl⟩
    change D.val.val ∈ Submodule.span ℂ {f}
    by_cases hD : D.val.val = 0
    · rw [hD]
      exact Submodule.zero_mem _
    have hd : f ∣ D.val.val := by
      by_contra hn
      exact h ⟨D.val.val, D.val.property, D.property, hn⟩
    obtain ⟨v, hv⟩ := hd
    have hm : f * v ≠ 0 := hv ▸ hD
    have he := IsHomogeneous.totalDegree (show D.val.val.IsHomogeneous 1 from D.val.property) hD
    rw [hv, totalDegree_mul_of_isDomain hf.ne_zero (mul_ne_zero_iff.mp hm).2] at he
    have hp := degree_pos_prime hf
    have hc := totalDegree_eq_zero_iff_eq_C.mp (show v.totalDegree = 0 by omega)
    apply Submodule.mem_span_singleton.mpr
    exact ⟨v.coeff 0, by rw [MvPolynomial.smul_eq_C_mul, ← hc, mul_comm, ← hv]⟩
  have hdim := Submodule.finrank_mono hle
  rw [LinearMap.finrank_range_of_inj hi, finrank_span_singleton hf.ne_zero] at hdim
  have hsum := (pointEval 1 p).finrank_range_add_finrank_ker
  have hle' := (LinearMap.range (pointEval 1 p)).finrank_le
  rw [finrank_forms] at hsum
  rw [Module.finrank_self] at hle'
  change finrank ℂ _ + finrank ℂ K = 3 at hsum
  omega

/-- An irreducible plane curve has a point outside any finite union of rays. -/
theorem exists_point_avoiding_rays {f : Polynomial} (hf : Prime f)
    (u : Finset (Fin 3 → ℂ)) :
    ∃ x : Fin 3 → ℂ, eval x f = 0 ∧ ∀ p ∈ u, ∀ c : ℂ, x ≠ c • p := by
  classical
  have avoid : ∃ H : Polynomial, (¬ f ∣ H) ∧
      ∀ p ∈ u, ∀ c : ℂ, eval (c • p) H = 0 := by
    induction u using Finset.induction_on with
    | empty => exact ⟨1, hf.not_dvd_one, fun _ hp => (Finset.notMem_empty _ hp).elim⟩
    | insert p u _ ih =>
      obtain ⟨H, hH, hz⟩ := ih
      obtain ⟨L, hL, hp, hn⟩ := exists_line_not_dvd hf p
      refine ⟨L * H, fun hd => (hf.dvd_or_dvd hd).elim hn hH, ?_⟩
      intro y hy c
      rw [map_mul]
      rcases Finset.mem_insert.mp hy with rfl | hu
      · rw [eval_smul_of_homogeneous hL, hp, mul_zero, zero_mul]
      · rw [hz _ hu, mul_zero]
  obtain ⟨H, hH, hz⟩ := avoid
  by_contra h
  apply hH
  apply dvd_of_vanishes_on_reduced hf.squarefree
  intro x hx
  by_contra hne
  exact h ⟨x, hx, fun p hp c he => hne (he ▸ hz p hp c)⟩

private theorem exists_nonbase_zero {g : Polynomial} (hg : Prime g) (F : Polynomial)
    (b : ℕ) (hb : 4 ≤ b) :
    ∃ x : Fin 3 → ℂ, eval x g = 0 ∧ ¬IsBasePoint (pairing F) (7 - b) b x := by
  classical
  obtain ⟨u, _, hcover⟩ := finite_projective_base (pairing F) (7 - b) b (by omega) hb
  obtain ⟨x, hx, havoid⟩ := exists_point_avoiding_rays hg (insert 0 u)
  refine ⟨x, hx, ?_⟩
  intro hbase
  have hn : x ≠ 0 := by
    intro e
    exact havoid 0 (Finset.mem_insert_self _ _) 1 (by rw [one_smul, e])
  obtain ⟨p, hp, c, _, he⟩ := hcover x hn hbase
  exact havoid p (Finset.mem_insert_of_mem hp) c he

/-- A finite apolar base locus lets one avoid any fixed list of components,
in particular every component of a fixed nonzero polynomial. -/
theorem exists_coprime_apolar (F : Polynomial) {q : Polynomial} (hqn : q ≠ 0)
    (b : ℕ) (hb : 4 ≤ b) :
    ∃ R : Polynomial, Apolar F b R ∧ IsRelPrime q R := by
  classical
  let s := (factors q).toFinset
  have hp (g : s) : Prime g.val := prime_of_factor _ (Multiset.mem_toFinset.mp g.property)
  choose p hpz hpnb using fun g : s => exists_nonbase_zero (hp g) F b hb
  let W := LinearMap.ker (contraction (pairing F) b (7 - b))
  have hex (g : s) : ∃ R ∈ W, pointEval b (p g) R ≠ 0 := by
    by_contra h
    apply hpnb g
    intro R hR hzero
    by_contra hz
    apply h
    refine ⟨⟨R, hR⟩, LinearMap.mem_ker.mpr ?_, hz⟩
    apply LinearMap.ext
    intro D
    change pairing F (R * D.val) = 0
    rw [mul_comm, hzero D.val D.property]
  obtain ⟨R, hR, havoid⟩ := Module.Dual.exists_forall_mem_ne_zero_of_forall_exists
    (K := ℂ) (M := Forms b) (ι := ↥s) W (fun g : s => pointEval b (p g)) hex
  refine ⟨R.val, ⟨R.property, ?_⟩, (isRelPrime_iff_no_prime_factors hqn).mpr ?_⟩
  · intro D hD
    exact LinearMap.congr_fun (LinearMap.mem_ker.mp hR) (⟨D, hD⟩ : Forms (7 - b))
  intro d hdq hdr hd
  obtain ⟨g, hg, he⟩ := exists_mem_factors_of_dvd hqn hd.irreducible hdq
  let i : s := ⟨g, Multiset.mem_toFinset.mpr hg⟩
  obtain ⟨v, hv⟩ : i.val ∣ R.val := he.dvd'.trans hdr
  apply havoid i
  rw [pointEval_apply, hv, map_mul, hpz, zero_mul]

end TernarySeptic

end
