import TernarySeptic.Triple
import TernarySeptic.InteriorSmooth

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000

noncomputable section
namespace TernarySeptic.Triple
open MvPolynomial Double OnePower

/-- A quartic whose restriction to P has a triple zero at p and is
nonzero on the line must have nonzero normal derivative at p. -/
theorem normal_coeff {F P S U N : Polynomial} {p : Point}
    (hr : middleRank F = 9) (hP : P.IsHomogeneous 1) (hp : Prime P)
    (hq : Apolar F 3 (P * P * P)) (hw : Wide F P) (hn : p ≠ 0)
    (hz : eval p P = 0) (hS : S.IsHomogeneous 1) (hs : eval p S = 0)
    (hnd : ¬ P ∣ S) (he : Lifts F 3 (P * P * S) p)
    (hU : U.IsHomogeneous 3) (hN : N.IsHomogeneous 1)
    (hQ : Apolar F 4 (P * U + S^3 * N)) (hno : ¬ P ∣ N) : eval p U ≠ 0 := by
  intro hu
  obtain ⟨V, W, hV, hW, hVW⟩ :=
    ray (d := 2) (by decide) hn hP hp hz hS hs hnd hU hu
  let D := P * W + S^2 * N
  have hD : D.IsHomogeneous 3 := (hP.mul hW).add ((hS.pow 2).mul hN)
  have hzero (R : Polynomial) (hR : R.IsHomogeneous 3) (hRz : eval p R = 0) :
      pairing F (P * D * R) = 0 := by
    obtain ⟨A, B, hA, hB, hAB⟩ :=
      ray (d := 2) (by decide) hn hP hp hz hS hs hnd hR hRz
    have h1 : P * D * (P * A) = P * P * P * (W * A) + P * P * S * (S * N * A) := by
      unfold D
      ring
    have h2 : P * D * (S * B) = (P * U + S^3 * N) * (P * B) - P * P * P * (V * B) := by
      unfold D
      rw [hVW]
      ring
    rw [hAB, mul_add, h1, h2, map_add, map_add, map_sub, hq.2 _ (hW.mul hA),
      he.2 _ ((hS.mul hN).mul hA), hQ.2 _ (hP.mul hB), hq.2 _ (hV.mul hB),
      map_mul, map_mul, hs, zero_mul, zero_mul, sub_self, add_zero, add_zero]
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hn
  change p k ≠ 0 at hk
  let a := pairing F (P * D * X k ^ 3) / p k ^ 3
  have hval (R : Polynomial) (hR : R.IsHomogeneous 3) :
      pairing F (P * D * R) = a * eval p R := by
    let b := eval p R / p k ^ 3
    have hh := hR.sub ((isHomogeneous_X_pow k 3).C_mul b)
    have h := hzero _ hh (by
      rw [map_sub, map_mul, eval_C, map_pow, eval_X, show b = eval p R / p k ^ 3 from rfl,
        div_mul_cancel₀ _ (pow_ne_zero _ hk), sub_self])
    rw [mul_sub, mul_left_comm (P * D) (C b), map_sub, ← MvPolynomial.smul_eq_C_mul,
      map_smul, smul_eq_mul, sub_eq_zero] at h
    rw [h]
    unfold a b
    ring
  let H := C (a / p k) * (P * P * S * X k)
  have hH : H.IsHomogeneous 4 := (he.1.mul (isHomogeneous_X ℂ k)).C_mul _
  have hHH : P * P ∣ H :=
    dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _
  have ha : Apolar F 4 (P * D - H) := by
    refine ⟨(hP.mul hD).sub hH, ?_⟩
    intro R hR
    unfold H
    rw [sub_mul, mul_assoc (C _), mul_assoc (P * P * S), map_sub,
      ← MvPolynomial.smul_eq_C_mul, map_smul, smul_eq_mul, hval R hR,
      he.2 _ ((isHomogeneous_X ℂ k).mul hR), map_mul, eval_X, ← mul_assoc,
      div_mul_cancel₀ _ hk, sub_self]
  have hss : Apolar F 4 (P * P * (S * S)) := by
    rw [← mul_assoc]
    exact lift_kills he hS hs
  have hss' : ¬ P ∣ S * S := fun h => (hp.dvd_or_dvd h).elim hnd hnd
  have hd := double_factor hr hp hq hw hss hss' _ ha
    (dvd_sub (dvd_mul_right _ _) ((dvd_mul_right P P).trans hHH))
  have hpd := cancel hp ((dvd_sub_left hHH).mp hd)
  have hsn : P ∣ S^2 * N := (dvd_add_right (dvd_mul_right P W)).mp hpd
  rw [sq] at hsn
  exact (hp.dvd_or_dvd hsn).elim hss' hno

end TernarySeptic.Triple
end
