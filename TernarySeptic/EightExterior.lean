import TernarySeptic.MiddleRank
import TernarySeptic.DoubleLine
import TernarySeptic.DoublePower

set_option autoImplicit false
set_option warningAsError true
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 700000

noncomputable section
namespace TernarySeptic

open MvPolynomial Double

/-- The exterior quintic polar is cancelled by subtracting one septic
power at its point. The residual first polar is then binary. -/
theorem exterior_binary {F P : Polynomial} {p : Fin 3 → ℂ} {c : ℂ}
    (hP : P.IsHomogeneous 1) (he : eval p P ≠ 0)
    (hg : ∀ D : Polynomial, D.IsHomogeneous 5 → secondPolar F P D = c * eval p D) :
    binary (polar (F - C (c / eval p (P * P)) * linearForm p ^ 7) P) P := by
  intro D hD
  have he' : eval p (P * P) ≠ 0 := by
    rw [map_mul]
    exact mul_ne_zero he he
  have hh := hg D hD
  change pairing F (P * P * D) = c * eval p D at hh
  have ha : (P * P * D).IsHomogeneous 7 := (hP.mul hP).mul hD
  rw [polar_apply, ← mul_assoc, pairing_remove F p _ ha, hh, map_mul (eval p) (P * P) D,
    ← mul_assoc, div_mul_cancel₀ _ he', sub_self]

/-- Subtracting a multiple of the double line lets one arrange that
any quadratic relation of the binary polar vanishes at the exterior
point. The resulting cubic is apolar to the original septic, hence
divisible by the double line. -/
theorem exterior_minimal {F P : Polynomial} {p : Fin 3 → ℂ} {u : ℂ}
    (hP : P.IsHomogeneous 1) (hp : P ≠ 0) (he : eval p P ≠ 0)
    (hc : ∀ R : Polynomial, Apolar F 3 R →
      ∃ L : Polynomial, L.IsHomogeneous 1 ∧ R = P * P * L)
    (hb : binary (polar (F - C u * linearForm p ^ 7) P) P) :
    minimal (polar (F - C u * linearForm p ^ 7) P) P 2 := by
  let G := F - C u * linearForm p ^ 7
  intro q hq
  have he' : eval p (P * P) ≠ 0 := by
    rw [map_mul]
    exact mul_ne_zero he he
  let v := eval p q / eval p (P * P)
  let B := C v * (P * P)
  have hB : B.IsHomogeneous 2 := (hP.mul hP).C_mul v
  have hdiv : P ∣ B := dvd_mul_of_dvd_right (dvd_mul_right P P) _
  have hk : kills (polar G P) 2 B :=
    multiple_kills hP hb (by decide) (by decide) hB hdiv
  have hz : eval p (q - B) = 0 := by
    unfold B v
    rw [map_sub, map_mul (eval p) (C _) _, eval_C, div_mul_cancel₀ _ he', sub_self]
  have hh : (P * (q - B)).IsHomogeneous 3 := hP.mul (hq.1.sub hB)
  have ha : Apolar F 3 (P * (q - B)) := by
    refine ⟨hh, ?_⟩
    intro D hD
    have h7 : (P * (q - B) * D).IsHomogeneous 7 := hh.mul hD
    have hzero : pairing G (P * (q - B) * D) = 0 := by
      rw [mul_assoc, ← polar_apply, sub_mul, map_sub, hq.2 D hD, hk.2 D hD, sub_self]
    unfold G at hzero
    rwa [pairing_remove F p u h7, map_mul (eval p) _ D, map_mul (eval p) P _, hz,
      mul_zero, zero_mul, mul_zero, sub_zero] at hzero
  obtain ⟨L, _, hl⟩ := hc _ ha
  have hL : q - B = P * L := mul_left_cancel₀ hp (hl.trans (mul_assoc P P L))
  rw [sub_eq_iff_eq_add.mp hL]
  exact dvd_add (dvd_mul_right _ _) hdiv

/-- The middle-rank-eight case in which the polar's point is off the
doubled line. A quartic relation costs sixteen residual powers. The cubic
case uses the two-power correction on the line. -/
theorem repeated_eight_exterior {F P : Polynomial} {p : Fin 3 → ℂ} {c : ℂ}
    (hF : Septic F) (hP : P.IsHomogeneous 1) (hp : Prime P) (he : eval p P ≠ 0)
    (hg : ∀ D : Polynomial, D.IsHomogeneous 5 → secondPolar F P D = c * eval p D)
    (hc : ∀ R : Polynomial, Apolar F 3 R ↔
      ∃ L : Polynomial, L.IsHomogeneous 1 ∧ eval p L = 0 ∧ R = P * P * L) :
    RankLE F 17 := by
  let u := c / eval p (P * P)
  let G := F - C u * linearForm p ^ 7
  have hG : Septic G := IsHomogeneous.sub hF (IsHomogeneous.C_mul (seventh_power_septic p) u)
  have hb : binary (polar G P) P := exterior_binary hP he hg
  have hm : minimal (polar G P) P 2 := by
    refine exterior_minimal hP hp.ne_zero he ?_ hb
    intro R hR
    obtain ⟨L, hl, _, e⟩ := (hc R).mp hR
    exact ⟨L, hl, e⟩
  by_cases h : minimal (polar G P) P 3
  · exact rankLE_restore (quartic_sixteen hG hP hp hb h)
  have hs := cubic_plus_power hG hP hp he hb hm h u
  unfold G at hs
  rwa [sub_add_cancel] at hs

end TernarySeptic
end
