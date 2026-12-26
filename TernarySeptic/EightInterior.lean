import TernarySeptic.MiddleRank
import TernarySeptic.DoubleSystem
import TernarySeptic.Tangent

set_option autoImplicit false
set_option warningAsError true
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 700000

noncomputable section
namespace TernarySeptic.Interior
open MvPolynomial Double

abbrev Pt := Fin 3 → ℂ

/-- The lines through a point determine its projective class. -/
theorem on_ray {p t : Pt} (hp : p ≠ 0)
    (h : ∀ L : Polynomial, L.IsHomogeneous 1 → eval p L = 0 → eval t L = 0) :
    ∃ r : ℂ, t = r • p := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hp
  change p j ≠ 0 at hj
  refine ⟨t j / p j, ?_⟩
  funext i
  have hl : (C (p j) * X i - C (p i) * X j : Polynomial).IsHomogeneous 1 :=
    (isHomogeneous_C_mul_X _ _).sub (isHomogeneous_C_mul_X _ _)
  have he := h _ hl (by rw [map_sub, map_mul, map_mul, eval_C, eval_C, eval_X, eval_X, mul_comm, sub_self])
  rw [map_sub, map_mul, map_mul, eval_C, eval_C, eval_X, eval_X, sub_eq_zero] at he
  change t i = t j / p j * p i
  apply mul_left_cancel₀ hj
  rw [he, ← mul_assoc, mul_comm (p j) (t j / p j), div_mul_cancel₀ _ hj, mul_comm]

theorem tangent_mul {p v : Pt} {L : Polynomial} (hz : eval p L = 0) (B : Polynomial) :
    tangentEval p v (L * B) = tangentEval p v L * eval p B := by
  change (∑ i, v i * eval p (pderiv i (L * B))) =
    (∑ i, v i * eval p (pderiv i L)) * eval p B
  simp only [pderiv_mul, map_add, map_mul, hz, zero_mul, add_zero, Finset.sum_mul, mul_assoc]

theorem radial {p v : Pt} (hp : p ≠ 0)
    (h : ∀ L : Polynomial, L.IsHomogeneous 1 → eval p L = 0 → tangentEval p v L = 0) :
    ∃ r : ℂ, v = r • p := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hp
  change p j ≠ 0 at hj
  have hx (i : Fin 3) : tangentEval p v (X i) = v i := by
    change (∑ k, v k * eval p (pderiv k (X i))) = v i
    rw [Finset.sum_eq_single i, pderiv_X_self, map_one, mul_one]
    · intro k _ hki
      rw [pderiv_X_of_ne (Ne.symm hki), map_zero, mul_zero]
    exact fun hn => False.elim (hn (Finset.mem_univ _))
  refine ⟨v j / p j, ?_⟩
  funext i
  have hl : (C (p j) * X i - C (p i) * X j : Polynomial).IsHomogeneous 1 :=
    (isHomogeneous_C_mul_X _ _).sub (isHomogeneous_C_mul_X _ _)
  have he := h _ hl (by rw [map_sub, map_mul, map_mul, eval_C, eval_C, eval_X, eval_X, mul_comm, sub_self])
  rw [map_sub, ← MvPolynomial.smul_eq_C_mul, ← MvPolynomial.smul_eq_C_mul,
    map_smul, map_smul, smul_eq_mul, smul_eq_mul, hx, hx, sub_eq_zero] at he
  change v i = v j / p j * p i
  apply mul_left_cancel₀ hj
  rw [he, ← mul_assoc, mul_comm (p j) (v j / p j), div_mul_cancel₀ _ hj, mul_comm]

private theorem pure_dvd {F P D : Polynomial} {p : Pt} {c a : ℂ}
    (hP : P.IsHomogeneous 1) (hp : p ≠ 0) (hc : c ≠ 0)
    (hg : ∀ B : Polynomial, B.IsHomogeneous 5 → secondPolar F P B = c * eval p B)
    (hm : minimal (polar F P) P 3)
    (hD : D.IsHomogeneous 3)
    (hd : ∀ B : Polynomial, B.IsHomogeneous 3 → polar F P (D * B) = a * eval p B) :
    P ∣ D := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hp
  change p j ≠ 0 at hj
  let T := C (a / (c * p j ^ 2)) * X j ^ 2
  have hT : T.IsHomogeneous 2 := (isHomogeneous_X_pow _ _).C_mul _
  have he : c * eval p T = a := by
    unfold T
    rw [map_mul, eval_C, map_pow, eval_X, mul_left_comm,
      div_mul_cancel₀ _ (mul_ne_zero hc (pow_ne_zero _ hj))]
  have h : P ∣ D - P * T := by
    apply hm
    refine ⟨hD.sub (hP.mul hT), ?_⟩
    intro B hB
    have he' : polar F P (P * (T * B)) = c * eval p (T * B) := by
      rw [polar_apply, ← mul_assoc]
      exact hg _ (hT.mul hB)
    rw [sub_mul, map_sub, mul_assoc P T B, hd B hB, he', map_mul, ← mul_assoc c, he, sub_self]
  exact (dvd_sub_left (dvd_mul_right P T)).mp h

private theorem base {F P : Polynomial} {p t : Pt} {c : ℂ}
    (hP : P.IsHomogeneous 1) (hpr : Prime P) (he : eval p P = 0)
    (hp : p ≠ 0) (hg : ∀ B : Polynomial, B.IsHomogeneous 5 → secondPolar F P B = c * eval p B)
    (hm : minimal (polar F P) P 3)
    (ht : t ≠ 0) (hb : IsBasePoint (pairing F) 3 4 t) :
    ∃ r : ℂ, r ≠ 0 ∧ t = r • p := by
  have htP : eval t P = 0 := by
    have hh : (P * P * (P * P)).IsHomogeneous 4 := (hP.mul hP).mul (hP.mul hP)
    have hz := hb _ hh (by
      intro D hD
      rw [mul_left_comm]
      change secondPolar F P (D * (P * P)) = 0
      rw [hg _ (hD.mul (hP.mul hP)), map_mul, map_mul (eval p) P P, he, zero_mul,
        mul_zero, mul_zero])
    rw [map_mul, map_mul] at hz
    by_contra h
    exact mul_ne_zero (mul_ne_zero h h) (mul_ne_zero h h) hz
  obtain ⟨A, hA, ha⟩ := (lift_iff (pairing F) 3 4 t).mpr hb
  have hdiv : P ∣ A := by
    apply hm
    refine ⟨hA, ?_⟩
    intro B hB
    rw [polar_apply, mul_left_comm, ha _ (hP.mul hB), map_mul, htP, zero_mul]
  obtain ⟨U, hu, rfl⟩ := divide_line hP (by decide) hA hdiv
  obtain ⟨M, hM, hmt, hnd⟩ := exists_line_not_dvd hpr t
  have hu' : P ∣ U * M := by
    apply hm
    refine ⟨hu.mul hM, ?_⟩
    intro B hB
    rw [polar_apply, mul_assoc U, ← mul_assoc P, ha _ (hM.mul hB), map_mul, hmt, zero_mul]
  obtain ⟨V, hv, rfl⟩ := divide_line hP (by decide) hu ((hpr.dvd_or_dvd hu').resolve_right hnd)
  have hr : ∃ r : ℂ, t = r • p := by
    apply on_ray hp
    intro L hL hl
    obtain ⟨j, hj⟩ := Function.ne_iff.mp ht
    change t j ≠ 0 at hj
    have hh := ha _ (hL.mul (isHomogeneous_X_pow j 3))
    rw [← mul_assoc P P, mul_assoc (P * P)] at hh
    change secondPolar F P (V * (L * X j ^ 3)) = eval t (L * X j ^ 3) at hh
    rw [hg _ (hv.mul (hL.mul (isHomogeneous_X_pow j 3))), map_mul, map_mul, hl,
      zero_mul, mul_zero, mul_zero, map_mul, map_pow, eval_X] at hh
    exact (mul_eq_zero.mp hh.symm).resolve_right (pow_ne_zero _ hj)
  obtain ⟨r, hr⟩ := hr
  exact ⟨r, fun e => ht (hr.trans (by rw [e, zero_smul])), hr⟩

/-- When every cubic relation of the first polar is divisible by the
line, the quartic base has no nontrivial tangent direction. -/
theorem quartic {F P : Polynomial} {p : Pt} {c : ℂ}
    (hF : Septic F) (hP : P.IsHomogeneous 1) (hpr : Prime P) (he : eval p P = 0)
    (hp : p ≠ 0) (hc : c ≠ 0)
    (hg : ∀ B : Polynomial, B.IsHomogeneous 5 → secondPolar F P B = c * eval p B)
    (hm : minimal (polar F P) P 3) : RankLE F 16 := by
  rcases rankLE_or_quartic_tangent hF with h | ⟨t,v,ht,hv,hb,D,hD,hd⟩
  · exact h
  exfalso
  obtain ⟨r, _, hr⟩ := base hP hpr he hp hg hm ht hb
  have htP : eval t P = 0 := by rw [hr, eval_smul_of_homogeneous hP, he, mul_zero]
  have hdiv : P ∣ D := by
    apply pure_dvd (a := tangentEval t v P * r ^ 3) hP hp hc hg hm hD
    intro B hB
    rw [polar_apply, mul_left_comm, hd _ (hP.mul hB), tangent_mul htP,
      show eval t B = r ^ 3 * eval p B by rw [hr, eval_smul_of_homogeneous hB], mul_assoc]
  obtain ⟨U, hu, rfl⟩ := divide_line hP (by decide) hD hdiv
  obtain ⟨M, hM, hmt, hnd⟩ := exists_line_not_dvd hpr t
  have hdiv' : P ∣ U * M := by
    apply pure_dvd (a := tangentEval t v M * r ^ 3) hP hp hc hg hm (hu.mul hM)
    intro B hB
    rw [polar_apply, mul_assoc U, ← mul_assoc P, hd _ (hM.mul hB), tangent_mul hmt,
      show eval t B = r ^ 3 * eval p B by rw [hr, eval_smul_of_homogeneous hB], mul_assoc]
  obtain ⟨V, hV, rfl⟩ := divide_line hP (by decide) hu ((hpr.dvd_or_dvd hdiv').resolve_right hnd)
  have hr' : ∃ a : ℂ, v = a • t := by
    apply radial ht
    intro L hL htL
    obtain ⟨j, hj⟩ := Function.ne_iff.mp ht
    change t j ≠ 0 at hj
    have hn : r ≠ 0 := fun e => ht (hr.trans (by rw [e, zero_smul]))
    have hl : eval p L = 0 := by
      rw [hr, eval_smul_of_homogeneous hL] at htL
      exact (mul_eq_zero.mp htL).resolve_left (pow_ne_zero _ hn)
    have hh := hd _ (hL.mul (isHomogeneous_X_pow j 3))
    rw [← mul_assoc P P, mul_assoc (P * P), tangent_mul htL] at hh
    change secondPolar F P (V * (L * X j ^ 3)) = tangentEval t v L * eval t (X j ^ 3) at hh
    rw [hg _ (hV.mul (hL.mul (isHomogeneous_X_pow j 3))), map_mul, map_mul, hl,
      zero_mul, mul_zero, mul_zero, map_pow, eval_X] at hh
    exact (mul_eq_zero.mp hh.symm).resolve_right (pow_ne_zero _ hj)
  obtain ⟨a, ha⟩ := hr'
  exact hv a ha

end TernarySeptic.Interior
end
