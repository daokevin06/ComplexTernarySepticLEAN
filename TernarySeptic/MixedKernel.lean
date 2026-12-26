import TernarySeptic.QuinticRank

/-!
# The binary quintic associated with a mixed cubic

Write g for the contraction by PL. The only linear relations of g
are the multiples of P. If a quadratic A independent of P kills g,
then P and A generate all its cubic and quartic relations.
-/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000

noncomputable section
namespace TernarySeptic.Mixed
open MvPolynomial Module Double

private def mult {Q : Polynomial} {k : ℕ} (hQ : Q.IsHomogeneous k) {d n : ℕ} (e : k+d = n) :
    Forms d →ₗ[ℂ] Forms n where
  toFun D := ⟨Q * D.val, e ▸ hQ.mul (show D.val.IsHomogeneous d from D.property)⟩
  map_add' D E := Subtype.ext (mul_add Q D.val E.val)
  map_smul' c D := Subtype.ext (show Q * (c • D.val) = c • (Q * D.val) by rw [mul_smul_comm])

theorem quintic_rank {F P L : Polynomial} (hP : P.IsHomogeneous 1) (hp : Prime P)
    (hL : L.IsHomogeneous 1) (hl : Prime L)
    (hgen : ∀ R, Apolar F 3 R → ∃ c : ℂ, R = C c * (P * P * L)) :
    2 ≤ finrank ℂ (LinearMap.range (contraction (polar F (P*L)) 1 4)) := by
  let N := contraction (polar F (P*L)) 1 4
  have hk : LinearMap.ker N ≤ multiples P 1 := by
    intro D hD
    have ha : Apolar F 3 (P*L*D.val) := by
      refine ⟨(hP.mul hL).mul (show D.val.IsHomogeneous 1 from D.property), ?_⟩
      intro T hT
      rw [mul_assoc]
      exact LinearMap.congr_fun (LinearMap.mem_ker.mp hD) (⟨T,hT⟩ : Forms 4)
    obtain ⟨c,hc⟩ := hgen _ ha
    rw [show C c * (P * P * L) = P * L * (P * C c) by ring] at hc
    exact ⟨C c, mul_left_cancel₀ (mul_ne_zero hp.ne_zero hl.ne_zero) hc⟩
  have hdim := Submodule.finrank_mono hk
  rw [dim_multiples hP hp.ne_zero 1 (by decide)] at hdim
  have ht := N.finrank_range_add_finrank_ker
  rw [finrank_forms] at ht
  norm_num [Nat.choose] at ht hdim
  change 2 ≤ finrank ℂ (LinearMap.range N)
  omega

private theorem both_ranks {g : Functional} {d : ℕ} (hd : d = 1 ∨ d = 2)
    (hr : 2 ≤ finrank ℂ (LinearMap.range (contraction g 1 4))) :
    2 ≤ finrank ℂ (LinearMap.range (contraction g (2+d) (3-d))) := by
  rw [contraction_rank_symm]
  rcases hd with rfl | rfl
  · have hn : ¬ ∀ D : Polynomial, D.IsHomogeneous 5 → g D = 0 := by
      intro h
      have hz : contraction g 1 4 = 0 := by
        apply LinearMap.ext
        intro U
        apply LinearMap.ext
        intro V
        exact h _ ((show U.val.IsHomogeneous 1 from U.property).mul
          (show V.val.IsHomogeneous 4 from V.property))
      rw [hz, LinearMap.range_zero, finrank_bot] at hr
      omega
    change 2 ≤ finrank ℂ (LinearMap.range (contraction g 2 3))
    by_contra! h
    have he := QuinticRank.first_le_one hn (Nat.le_of_lt_succ h)
    omega
  exact hr

private theorem relation {g : Functional} {P A D : Polynomial} {d : ℕ}
    (hP : P.IsHomogeneous 1) (hp : Prime P) (hA : A.IsHomogeneous 2) (hn : ¬ P ∣ A)
    (hg : ∀ T : Polynomial, T.IsHomogeneous 4 → g (P*T) = 0)
    (ha : ∀ T : Polynomial, T.IsHomogeneous 3 → g (A*T) = 0)
    (hr : 2 ≤ finrank ℂ (LinearMap.range (contraction g 1 4)))
    (hd : d = 1 ∨ d = 2) (hD : D.IsHomogeneous (2+d))
    (hz : (⟨D,hD⟩ : Forms (2+d)) ∈ LinearMap.ker (contraction g (2+d) (3-d))) :
    ∃ U V : Polynomial, U.IsHomogeneous (1+d) ∧ V.IsHomogeneous d ∧ D = P*U + A*V := by
  let M := (mult hP (show 1+(1+d) = 2+d by omega)).coprod (mult hA (show 2+d = 2+d from rfl))
  let K := LinearMap.ker (contraction g (2+d) (3-d))
  have hker (U : LinearMap.ker M) : P * U.val.1.val + A * U.val.2.val = 0 :=
    congrArg Subtype.val (LinearMap.mem_ker.mp U.property)
  let J : LinearMap.ker M →ₗ[ℂ] Forms d :=
    (LinearMap.snd ℂ _ _).comp (LinearMap.ker M).subtype
  have hJ : Function.Injective J := by
    intro U V h
    have he : U.val.2 = V.val.2 := h
    have hu := hker U
    rw [he, ← hker V] at hu
    exact Subtype.ext (Prod.ext (Subtype.ext (mul_left_cancel₀ hp.ne_zero
      (add_right_cancel hu))) he)
  have hle : LinearMap.range J ≤ multiples P d := by
    rintro _ ⟨U,rfl⟩
    have hdiv : P ∣ A * U.val.2.val := by
      rw [eq_neg_of_add_eq_zero_right (hker U)]
      exact dvd_neg.mpr (dvd_mul_right _ _)
    exact (hp.dvd_or_dvd hdiv).resolve_left hn
  have hdim := Submodule.finrank_mono hle
  rw [LinearMap.finrank_range_of_inj hJ, dim_multiples hP hp.ne_zero d (by omega)] at hdim
  have hM : LinearMap.range M ≤ K := by
    rintro _ ⟨⟨U,V⟩,rfl⟩
    apply LinearMap.mem_ker.mpr
    apply LinearMap.ext
    intro T
    have ht : T.val.IsHomogeneous (3-d) := T.property
    have hu := (show U.val.IsHomogeneous (1+d) from U.property).mul ht
    have hv := (show V.val.IsHomogeneous d from V.property).mul ht
    rw [show 1+d+(3-d) = 4 by omega] at hu
    rw [show d+(3-d) = 3 by omega] at hv
    change g ((P*U.val + A*V.val) * T.val) = 0
    rw [add_mul, map_add, mul_assoc, mul_assoc, hg _ hu, ha _ hv, add_zero]
  have he : LinearMap.range M = K := by
    apply Submodule.eq_of_le_of_finrank_le hM
    have h1 := M.finrank_range_add_finrank_ker
    have h2 := (contraction g (2+d) (3-d)).finrank_range_add_finrank_ker
    rw [finrank_prod, finrank_forms, finrank_forms] at h1
    rw [finrank_forms] at h2
    change _ + finrank ℂ K = _ at h2
    have h3 := both_ranks hd hr
    have count : (2+d+2).choose 2 + (d-1+2).choose 2 =
        (1+d+2).choose 2 + (d+2).choose 2 + 2 := by
      rcases hd with rfl | rfl <;> decide
    omega
  change (⟨D,hD⟩ : Forms (2+d)) ∈ K at hz
  rw [← he] at hz
  obtain ⟨⟨U,V⟩,hUV⟩ := hz
  exact ⟨U.val,V.val,U.property,V.property,(congrArg Subtype.val hUV).symm⟩

theorem extend {F P L A : Polynomial} {d : ℕ}
    (hP : P.IsHomogeneous 1) (hp : Prime P) (hA : A.IsHomogeneous 2) (hn : ¬ P ∣ A)
    (hq : Apolar F 3 (P*P*L)) (ha : Apolar F 4 (P*L*A))
    (hr : 2 ≤ finrank ℂ (LinearMap.range (contraction (polar F (P*L)) 1 4)))
    (hd : d = 1 ∨ d = 2) (f : Functional)
    (hx : ∀ U : Polynomial, U.IsHomogeneous (1+d) → f (P*U) = 0)
    (hy : ∀ V : Polynomial, V.IsHomogeneous d → f (A*V) = 0) :
    ∃ B : Polynomial, B.IsHomogeneous (3-d) ∧
      ∀ T : Polynomial, T.IsHomogeneous (2+d) → pairing F (P*L*B*T) = f T := by
  let g := polar F (P*L)
  have hg (T : Polynomial) (ht : T.IsHomogeneous 4) : g (P*T) = 0 := by
    change pairing F (P*L*(P*T)) = 0
    rw [show P*L*(P*T) = P*P*L*T by ring, hq.2 T ht]
  have hga (T : Polynomial) (ht : T.IsHomogeneous 3) : g (A*T) = 0 := by
    change pairing F (P*L*(A*T)) = 0
    rw [← mul_assoc, ha.2 T ht]
  let φ := f.comp (homogeneousSubmodule (Fin 3) ℂ (2+d)).subtype
  have hm : φ ∈ LinearMap.range (contraction g (3-d) (2+d)) := by
    rw [contraction_range, Submodule.mem_dualAnnihilator]
    intro D hD
    obtain ⟨U,V,hU,hV,he⟩ := relation hP hp hA hn hg hga hr hd D.property hD
    change f D.val = 0
    rw [he, map_add, hx U hU, hy V hV, add_zero]
  obtain ⟨B,hB⟩ := hm
  refine ⟨B.val,B.property,?_⟩
  intro T hT
  rw [mul_assoc (P*L)]
  exact LinearMap.congr_fun hB (⟨T,hT⟩ : Forms (2+d))

end TernarySeptic.Mixed
end
