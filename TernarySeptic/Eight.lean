import TernarySeptic.EightExterior
import TernarySeptic.EightQuintic
import TernarySeptic.Restriction
import TernarySeptic.ChooseChord
import TernarySeptic.InteriorChord
import TernarySeptic.InteriorSmooth

set_option autoImplicit false
set_option warningAsError true
set_option synthInstance.maxHeartbeats 170000
set_option maxHeartbeats 1000000

noncomputable section
namespace TernarySeptic
open MvPolynomial Module Double

namespace Interior

private theorem restriction_one {F P Q D : Polynomial} {p : Pt} {c : ℂ}
    (hr : middleRank F = 8) (hP : P.IsHomogeneous 1) (hpr : Prime P)
    (hg : ∀ B : Polynomial, B.IsHomogeneous 5 → secondPolar F P B = c * eval p B)
    (hQ : Apolar F 4 Q) (hn : ¬ P ∣ Q)
    (hD : kills (polar F P) 3 D) (hnd : ¬ P ∣ D) :
    ∀ A, Apolar F 4 A → ∃ b : ℂ, P ∣ A - C b * Q := by
  have hj := six_le_relations hP hpr.ne_zero hg hD hnd
  have hw := (contraction (pairing F) 4 3).finrank_range_add_finrank_ker
  rw [contraction_rank_symm, finrank_forms] at hw
  change middleRank F + _ = _ at hw
  rw [hr] at hw
  norm_num [Nat.choose] at hw
  have hh := component_le hP hpr hQ hn
  apply (component_dimension hP hpr hQ hn).mpr
  omega

private theorem chord_polar {F P R : Polynomial} {p x y : Pt} {c : ℂ}
    (hP : P.IsHomogeneous 1) (hx : eval x P = 0) (hy : eval y P = 0)
    (hg : ∀ B : Polynomial, B.IsHomogeneous 5 → secondPolar F P B = c * eval p B)
    (u v : ℂ) (B : Polynomial) (hB : B.IsHomogeneous 5) :
    secondPolar (chordResidual F R x y u v) P B = c * eval p B := by
  have h7 : (P * P * B).IsHomogeneous 7 := (hP.mul hP).mul hB
  rw [← hg B hB]
  change pairing (chordResidual F R x y u v) (P * P * B) = pairing F (P * P * B)
  unfold chordResidual
  rw [pairing_remove _ y _ h7, pairing_remove _ x _ h7, map_mul (eval x),
    map_mul (eval y), map_mul (eval x), map_mul (eval y), hx, hy]
  simp

private theorem chord {F P D : Polynomial} {p : Pt} {c : ℂ}
    (hF : Septic F) (hr : middleRank F = 8)
    (hP : P.IsHomogeneous 1) (hpr : Prime P) (he : eval p P = 0)
    (hp : p ≠ 0) (hc : c ≠ 0)
    (hg : ∀ B : Polynomial, B.IsHomogeneous 5 → secondPolar F P B = c * eval p B)
    (hk : ∀ R : Polynomial, Apolar F 3 R ↔
      ∃ L : Polynomial, L.IsHomogeneous 1 ∧ eval p L = 0 ∧ R = P * P * L)
    (hD : kills (polar F P) 3 D) (hnd : ¬ P ∣ D) : RankLE F 17 := by
  have hmin : minimal (polar F P) P 2 := by
    intro U hU
    have ha : Apolar F 3 (P * U) := by
      refine ⟨hP.mul hU.1, ?_⟩
      intro B hB
      rw [mul_assoc]
      exact hU.2 B hB
    obtain ⟨L, _, _, hl⟩ := (hk _).mp ha
    exact ⟨L, mul_left_cancel₀ hpr.ne_zero (hl.trans (mul_assoc P P L))⟩
  obtain ⟨Q,hQ,hcop⟩ := exists_coprime_apolar F hpr.ne_zero 4 (by decide)
  have hn : ¬ P ∣ Q := fun h => hpr.not_unit (hcop (dvd_refl P) h)
  have hres := restriction_one hr hP hpr hg hQ hn hD hnd
  have hv (R : Polynomial) (hR : Apolar F 3 R) : P ∣ R := by
    obtain ⟨L, _, _, rfl⟩ := (hk _).mp hR
    exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have hDP : Apolar F 4 (D * P) := by
    refine ⟨hD.1.mul hP, ?_⟩
    intro B hB
    rw [mul_comm D P, mul_assoc]
    exact hD.2 B hB
  obtain ⟨x,y,R,hx,hy,hxQ,hyQ,hR,hxr,hyr,hlift,_⟩ :=
    Secant.choose_chord hP hpr hQ hn hres hv hD.1 hDP hnd (fun _ : Empty => 0)
      (fun i => nomatch i)
  have hj : kills (polar F P) 3 R := by
    refine ⟨hR, ?_⟩
    intro B hB
    rw [polar_apply, mul_left_comm, hlift _ (hP.mul hB),
      map_mul (eval x), map_mul (eval y), hx, hy, zero_mul, zero_mul, mul_zero,
      mul_zero, sub_zero]
  have hnr : ¬ P ∣ R := by
    rintro ⟨U, hu⟩
    exact hxr (by rw [hu, map_mul, hx, zero_mul])
  have hs := interior_smooth hP hpr he hp hc hg hmin hj hnr
  let G := chordResidual F R x y (eval y Q) (eval x Q)
  have hG : Septic G := chord_septic hF _ _ _ _ _
  have hRG : Apolar G 3 R := two_power_cubic hR hxr hyr hlift
  have hv' (H : Polynomial) (hH : Apolar F 3 H) : eval x H = 0 ∧ eval y H = 0 := by
    obtain ⟨U, hU⟩ := hv H hH
    rw [hU, map_mul, map_mul, hx, hy, zero_mul, zero_mul]
    exact ⟨rfl, rfl⟩
  have hker : Cubics G P R := by
    intro H hH
    obtain ⟨a,ha⟩ := (chord_kernel hQ hxQ hyQ (mul_comm _ _) hv' hR hxr hyr hlift H).mp hH
    obtain ⟨L, _, _, hl⟩ := (hk _).mp ha
    exact ⟨a, L, hl⟩
  have h3 (N : Polynomial) (hN : N.IsHomogeneous 1) (hz : eval p N = 0) :
      Apolar G 3 (P ^ 2 * N) := by
    rw [sq]
    have ha := (hk (P * P * N)).mpr ⟨N,hN,hz,rfl⟩
    obtain ⟨ha₁,ha₂⟩ := hv' _ ha
    exact (ha.remove (by decide) ha₁ _).remove (by decide) ha₂ _
  have hg' (B : Polynomial) (hB : B.IsHomogeneous 5) :
      secondPolar G P B = c * eval p B := chord_polar hP hx hy hg _ _ B hB
  have h15 := interior_chord hG hP hpr he hRG hnr hs h3
    (fun _ ht hb => quintic_base hP hpr hnr hp hg' hker ht hb)
    (fun _ ht => quintic_radial hP hpr hnr hp hc hg' hker ht)
  unfold G chordResidual at h15
  exact rankLE_restore (rankLE_restore h15)

end Interior

/-- A repeated cubic system of middle rank eight gives a decomposition
of length at most seventeen. -/
theorem rankLE_of_middle_eight {F : Polynomial} (hF : Septic F)
    (h : HasRepeatedCubics F) (hr : middleRank F = 8) : RankLE F 17 := by
  obtain ⟨P,hP,hpr,p,c,hp,hc,hg,hk⟩ := repeated_eight h hr
  by_cases he : eval p P = 0
  · by_cases hm : minimal (polar F P) P 3
    · exact rankLE_mono (Interior.quartic hF hP hpr he hp hc hg hm) (by decide)
    unfold minimal at hm
    push_neg at hm
    obtain ⟨D,hD,hnd⟩ := hm
    exact Interior.chord hF hr hP hpr he hp hc hg hk hD hnd
  exact repeated_eight_exterior hF hP hpr he hg hk

end TernarySeptic
end
