import TernarySeptic.MiddleRank
import TernarySeptic.DoubleSystem
import TernarySeptic.Polar

/-!
# Smoothness of the new cubic at the interior point

Write a cubic vanishing at p as LA + NB in two independent lines
through p. A singularity at p forces both quadratic coefficients to
vanish there. Then the first polar contracted by B is a multiple of
evaluation at p, contradicting the minimal quadratic relations.
-/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000

noncomputable section
namespace TernarySeptic.Double
open MvPolynomial Module

private def times {L : Polynomial} (hL : L.IsHomogeneous 1) (d : ℕ) :
    Forms d →ₗ[ℂ] Forms (1+d) where
  toFun D := ⟨L * D.val, hL.mul (show D.val.IsHomogeneous d from D.property)⟩
  map_add' D E := Subtype.ext (mul_add L D.val E.val)
  map_smul' c D := Subtype.ext (show L * (c • D.val) = c • (L * D.val) by rw [mul_smul_comm])

/-- The five-dimensional space of multiples P·A with A(p)=0 and a
new cubic outside it give six independent relations. -/
theorem six_le_relations {F P D : Polynomial} {p : Fin 3 → ℂ} {c : ℂ}
    (hP : P.IsHomogeneous 1) (hp : P ≠ 0)
    (hg : ∀ B : Polynomial, B.IsHomogeneous 5 → secondPolar F P B = c * eval p B)
    (hD : kills (polar F P) 3 D) (hn : ¬ P ∣ D) :
    6 ≤ finrank ℂ (LinearMap.ker (contraction (polar F P) 3 3)) := by
  let E := pointEval 2 p
  let M := (times hP 2).comp (LinearMap.ker E).subtype
  have hi : Function.Injective M := by
    intro U V e
    exact Subtype.ext (Subtype.ext (mul_left_cancel₀ hp (congrArg Subtype.val e)))
  have hlt : LinearMap.range M < LinearMap.ker (contraction (polar F P) 3 3) := by
    constructor
    · rintro _ ⟨U,rfl⟩
      apply (ker_iff (k := 3) (n := 3) rfl).mpr
      refine ⟨(M U).property, ?_⟩
      intro T hT
      have hu : eval p U.val.val = 0 := U.property
      change pairing F (P * (P * U.val.val * T)) = 0
      rw [mul_assoc P U.val.val, ← mul_assoc P P]
      change secondPolar F P (U.val.val * T) = 0
      rw [hg _ ((show U.val.val.IsHomogeneous 2 from U.val.property).mul hT),
        map_mul, hu, zero_mul, mul_zero]
    · intro h
      have hm : (⟨D,hD.1⟩ : Forms 3) ∈ LinearMap.range M :=
        h ((ker_iff (k := 3) (n := 3) rfl).mpr hD)
      obtain ⟨U,hu⟩ := hm
      exact hn ⟨U.val.val, (congrArg Subtype.val hu).symm⟩
  have hdim := Submodule.finrank_lt_finrank_of_lt hlt
  rw [LinearMap.finrank_range_of_inj hi] at hdim
  change finrank ℂ (LinearMap.ker E) < finrank ℂ (LinearMap.ker (contraction (polar F P) 3 3)) at hdim
  have hsum := E.finrank_range_add_finrank_ker
  have hle := (LinearMap.range E).finrank_le
  rw [finrank_self] at hle
  rw [finrank_forms] at hsum
  norm_num [Nat.choose] at hsum
  omega

theorem ray {L N D : Polynomial} {p : Fin 3 → ℂ} {d : ℕ}
    (hd : d = 2 ∨ d = 3 ∨ d = 1) (hp0 : p ≠ 0) (hL : L.IsHomogeneous 1) (hp : Prime L)
    (he : eval p L = 0) (hN : N.IsHomogeneous 1) (hpn : eval p N = 0) (hn : ¬ L ∣ N)
    (hD : D.IsHomogeneous (1+d)) (hz : eval p D = 0) :
    ∃ A B : Polynomial, A.IsHomogeneous d ∧ B.IsHomogeneous d ∧ D = L*A + N*B := by
  let M := (times hL d).coprod (times hN d)
  have hker (U : LinearMap.ker M) : L * U.val.1.val + N * U.val.2.val = 0 :=
    congrArg Subtype.val (LinearMap.mem_ker.mp U.property)
  let J : LinearMap.ker M →ₗ[ℂ] Forms d :=
    (LinearMap.snd ℂ _ _).comp (LinearMap.ker M).subtype
  have hJ : Function.Injective J := by
    intro U V h
    have h' : U.val.2 = V.val.2 := h
    have hu := hker U
    rw [h', ← hker V] at hu
    exact Subtype.ext (Prod.ext (Subtype.ext (mul_left_cancel₀ hp.ne_zero
      (add_right_cancel hu))) h')
  have hle : LinearMap.range J ≤ multiples L d := by
    rintro _ ⟨U, rfl⟩
    have hdiv : L ∣ N * U.val.2.val := by
      rw [eq_neg_of_add_eq_zero_right (hker U)]
      exact dvd_neg.mpr (dvd_mul_right _ _)
    exact (hp.dvd_or_dvd hdiv).resolve_left hn
  have hdim := Submodule.finrank_mono hle
  rw [LinearMap.finrank_range_of_inj hJ, dim_multiples hL hp.ne_zero d (by omega)] at hdim
  let E := pointEval (1+d) p
  have hM : LinearMap.range M ≤ LinearMap.ker E := by
    rintro _ ⟨⟨A,B⟩, rfl⟩
    change eval p (L*A.val + N*B.val) = 0
    rw [map_add, map_mul, map_mul, he, hpn, zero_mul, zero_mul, add_zero]
  have hEq : LinearMap.range M = LinearMap.ker E := by
    apply Submodule.eq_of_le_of_finrank_le hM
    have h1 := M.finrank_range_add_finrank_ker
    rw [finrank_prod, finrank_forms] at h1
    have h2 := E.finrank_range_add_finrank_ker
    rw [finrank_forms] at h2
    have hpos : 1 ≤ finrank ℂ (LinearMap.range E) := by
      obtain ⟨k,hk⟩ := Function.ne_iff.mp hp0
      change p k ≠ 0 at hk
      let D' : Forms (1+d) := ⟨X k ^ (1+d), isHomogeneous_X_pow k (1+d)⟩
      apply Submodule.one_le_finrank_iff.mpr
      intro e
      have hm := LinearMap.mem_range_self E D'
      rw [e, Submodule.mem_bot] at hm
      change eval p (X k ^ (1+d)) = 0 at hm
      rw [map_pow, eval_X] at hm
      exact pow_ne_zero _ hk hm
    have count : (1+d+2).choose 2 + (d-1+2).choose 2 =
        (d+2).choose 2 + (d+2).choose 2 + 1 := by
      rcases hd with rfl | rfl | rfl <;> decide
    omega
  have hmem : (⟨D,hD⟩ : Forms (1+d)) ∈ LinearMap.ker E := hz
  rw [← hEq] at hmem
  obtain ⟨⟨A,B⟩,hAB⟩ := hmem
  exact ⟨A.val,B.val,A.property,B.property,(congrArg Subtype.val hAB).symm⟩

private theorem gradient_zero {p : Fin 3 → ℂ} {U : Polynomial} (hu : U.IsHomogeneous 1)
    (hz : ∀ i : Fin 3, eval p (pderiv i U) = 0) : U = 0 := by
  by_contra hn
  have hi (a : ℂ) : U ≠ C a * 1 := by
    intro he
    have hd := hu.totalDegree hn
    rw [he, mul_one, totalDegree_C] at hd
    omega
  obtain ⟨i,hi⟩ := exists_wronskian one_ne_zero hi
  have hd := homogeneous_pderiv (by decide : 1 ≤ 1) hu i
  have hc := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hd.totalDegree_le)
  have h := hz i
  rw [hc, eval_C] at h
  apply hi
  rw [pderiv_one, mul_zero, sub_zero, one_mul, hc, h, map_zero]

private theorem singular_coefficients {L N A B : Polynomial} {p : Fin 3 → ℂ}
    (hL : L.IsHomogeneous 1) (hp : Prime L) (he : eval p L = 0)
    (hN : N.IsHomogeneous 1) (hpn : eval p N = 0) (hn : ¬ L ∣ N)
    (hz : ∀ i, eval p (pderiv i (L*A + N*B)) = 0) :
    eval p A = 0 ∧ eval p B = 0 := by
  have hg : C (eval p A) * L + C (eval p B) * N = 0 := by
    apply gradient_zero (p := p) ((hL.C_mul _).add (hN.C_mul _))
    intro i
    rw [map_add, pderiv_C_mul, pderiv_C_mul, map_add, map_mul, map_mul, eval_C, eval_C]
    have hi := hz i
    simp only [map_add, pderiv_mul, map_mul, he, hpn, zero_mul, add_zero] at hi
    rw [mul_comm, mul_comm (eval p B), hi]
  have hb : eval p B = 0 := by
    by_contra h
    apply hn
    apply dvd_of_vanishes_on_reduced hp.squarefree
    intro x hx
    have hh := congrArg (eval x) hg
    rw [map_add, map_mul, map_mul, hx, mul_zero, zero_add, eval_C, map_zero] at hh
    exact (mul_eq_zero.mp hh).resolve_left h
  rw [hb, map_zero, zero_mul, add_zero] at hg
  have hA := (mul_eq_zero.mp hg).resolve_right hp.ne_zero
  have hh := congrArg (eval p) hA
  rw [eval_C, map_zero] at hh
  exact ⟨hh,hb⟩

theorem interior_smooth {F L R : Polynomial} {p : Fin 3 → ℂ} {c : ℂ}
    (hL : L.IsHomogeneous 1) (hp : Prime L) (he : eval p L = 0)
    (hp0 : p ≠ 0) (hc : c ≠ 0)
    (hf : ∀ D : Polynomial, D.IsHomogeneous 5 → secondPolar F L D = c * eval p D)
    (hm : minimal (polar F L) L 2) (hR : kills (polar F L) 3 R) (hn : ¬ L ∣ R) :
    ∃ i, eval p (pderiv i R) ≠ 0 := by
  obtain ⟨k,hk⟩ := Function.ne_iff.mp hp0
  change p k ≠ 0 at hk
  have hX := isHomogeneous_X ℂ k
  have hpol (D : Polynomial) (hD : D.IsHomogeneous 5) :
      polar F L (L * D) = c * eval p D := by
    rw [polar_apply, ← mul_assoc]
    exact hf D hD
  have hr : eval p R = 0 := by
    have h := hR.2 _ (hL.mul (isHomogeneous_X_pow k 2))
    rw [mul_left_comm, hpol _ (hR.1.mul (isHomogeneous_X_pow k 2)), map_mul, map_pow, eval_X] at h
    exact (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hc)).resolve_right (pow_ne_zero 2 hk)
  obtain ⟨N,hN,hpn,hnN⟩ := exists_line_not_dvd hp p
  obtain ⟨A,B,hA,hB,hAB⟩ := ray (d := 2) (Or.inl rfl) hp0 hL hp he hN hpn hnN hR.1 hr
  by_contra! hz
  rw [hAB] at hz
  obtain ⟨ha,hb⟩ := singular_coefficients hL hp he hN hpn hnN hz
  have hNb (T : Polynomial) (hT : T.IsHomogeneous 3) : polar F L (N*B*T) = 0 := by
    have h := hR.2 T hT
    rw [hAB, add_mul, map_add, mul_assoc L, hpol _ (hA.mul hT), map_mul, ha, zero_mul,
      mul_zero, zero_add] at h
    exact h
  have hzero (D : Polynomial) (hD : D.IsHomogeneous 4) (hd : eval p D = 0) :
      polar F L (B*D) = 0 := by
    obtain ⟨U,V,hU,hV,h⟩ := ray (d := 3) (Or.inr (Or.inl rfl)) hp0 hL hp he hN hpn hnN hD hd
    rw [h, mul_add, map_add, mul_left_comm B L, hpol _ (hB.mul hU), map_mul, hb,
      zero_mul, mul_zero, zero_add, mul_left_comm B N, ← mul_assoc, hNb V hV]
  let s := polar F L (B * X k^4) / (c * p k^5)
  have hdiv : L ∣ B - C s * (L * X k) := by
    apply hm
    refine ⟨hB.sub ((hL.mul hX).C_mul s), ?_⟩
    intro D hD
    let t := eval p D / (p k)^4
    have hv := hzero (D - C t * X k ^ 4)
      (hD.sub ((isHomogeneous_X_pow k 4).C_mul t)) (by
        rw [map_sub, map_mul, eval_C, map_pow, eval_X]
        exact sub_eq_zero.mpr (div_mul_cancel₀ _ (pow_ne_zero 4 hk)).symm)
    rw [mul_sub, map_sub, mul_left_comm B (C t), ← MvPolynomial.smul_eq_C_mul,
      map_smul, smul_eq_mul, sub_eq_zero] at hv
    rw [sub_mul, map_sub, hv, mul_assoc (C s), ← MvPolynomial.smul_eq_C_mul, map_smul,
      smul_eq_mul, mul_assoc L, hpol _ (hX.mul hD), map_mul (eval p), eval_X]
    unfold s t
    field_simp
    ring
  have hLB := (dvd_sub_left (dvd_mul_of_dvd_right (dvd_mul_right L (X k)) (C s))).mp hdiv
  apply hn
  rw [hAB]
  exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_right hLB N)

end TernarySeptic.Double
end
