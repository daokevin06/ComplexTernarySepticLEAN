import TernarySeptic.Cases
import TernarySeptic.Eight
import TernarySeptic.NineWidth
import TernarySeptic.ResidualDimension

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 170000

noncomputable section
namespace TernarySeptic
open MvPolynomial OnePower

private theorem prime_factor_of_line {P D : Polynomial}
    (hP : P.IsHomogeneous 1) (hn : P ≠ 0) (hp : Prime D) (hd : D ∣ P) :
    D.IsHomogeneous 1 := by
  apply homogeneous_line_factor hP hn _ hd
  obtain ⟨A, ha⟩ := hd
  have h : D * A ≠ 0 := ha ▸ hn
  have he := hP.totalDegree hn
  rw [ha, totalDegree_mul_of_isDomain hp.ne_zero (mul_ne_zero_iff.mp h).2] at he
  have ht := nonunit_degree hp.ne_zero hp.not_unit
  omega

/-- Proportional linear factors can be replaced by one triple line,
preserving the cubic kernel and the restriction conditions. -/
private theorem triple_generator {F P L : Polynomial}
    (hP : P.IsHomogeneous 1) (hL : L.IsHomogeneous 1) (hn : L ≠ 0) (hd : P ∣ L)
    (hq : Apolar F 3 (P * P * L))
    (hgen : ∀ R, Apolar F 3 R → ∃ c : ℂ, R = C c * (P * P * L))
    (hw : ∀ d, Prime d → d ∣ P * P * L → Wide F d) :
    Apolar F 3 (P * P * P) ∧
    (∀ R, Apolar F 3 R → ∃ c : ℂ, R = C c * (P * P * P)) ∧
    (∀ d, Prime d → d ∣ P * P * P → Wide F d) := by
  obtain ⟨T,hT,ht⟩ := Double.divide_line hP (by decide) hL hd
  let c := coeff 0 T
  have he : T = C c := totalDegree_eq_zero_iff_eq_C.mp
    (Nat.eq_zero_of_le_zero hT.totalDegree_le)
  have hc : c ≠ 0 := fun e => hn (by rw [ht, he, e, map_zero, mul_zero])
  have eq : P * P * L = C c * (P * P * P) := by
    rw [ht, he]
    ring
  refine ⟨⟨(hP.mul hP).mul hP, ?_⟩, ?_, ?_⟩
  · intro D hD
    have hh := hq.2 D hD
    rw [eq, mul_assoc, ← MvPolynomial.smul_eq_C_mul, map_smul, smul_eq_mul] at hh
    exact (mul_eq_zero.mp hh).resolve_left hc
  · intro R hR
    obtain ⟨a, ha⟩ := hgen R hR
    exact ⟨a * c, by rw [ha, eq, map_mul, mul_assoc (C a) (C c)]⟩
  intro d hp hdiv
  apply hw d hp
  rw [eq]
  exact dvd_mul_of_dvd_right hdiv _

/-- Only the two width-at-least-two cubic configurations need to be
supplied to finish the global upper bound. -/
theorem upper_from_wide
    (triple : ∀ F P : Polynomial, Septic F → middleRank F = 9 →
      P.IsHomogeneous 1 → Prime P → Apolar F 3 (P * P * P) →
      (∀ D, Apolar F 3 D → ∃ c : ℂ, D = C c * (P * P * P)) →
      (∀ d, Prime d → d ∣ P * P * P → Wide F d) → RankLE F 17)
    (mixed : ∀ F P L : Polynomial, Septic F → middleRank F = 9 →
      P.IsHomogeneous 1 → Prime P → L.IsHomogeneous 1 → Prime L → ¬ P ∣ L →
      Apolar F 3 (P * P * L) →
      (∀ D, Apolar F 3 D → ∃ c : ℂ, D = C c * (P * P * L)) →
      (∀ d, Prime d → d ∣ P * P * L → Wide F d) → RankLE F 17)
    (F : Polynomial) (hF : Septic F) : RankLE F 17 := by
  rcases septic_cases hF with h | ⟨P,hP,hp,hq⟩ | h
  · exact h
  · exact rankLE_of_double_line hF hP hp hq
  rcases repeated_middle_rank h with hr | hr
  · exact rankLE_of_middle_eight hF h hr
  obtain ⟨P,L,hP,hp,hL,hn,hq,hgen⟩ := repeated_nine h hr
  have hlines (D : Polynomial) (hd : Prime D) (hdiv : D ∣ P * P * L) :
      D.IsHomogeneous 1 := by
    rcases hd.dvd_or_dvd hdiv with hpp | hl
    · exact prime_factor_of_line hP hp.ne_zero hd ((hd.dvd_or_dvd hpp).elim id id)
    exact prime_factor_of_line hL hn hd hl
  have hqn := mul_ne_zero (mul_ne_zero hp.ne_zero hp.ne_zero) hn
  rcases rankLE_or_wide hF hr h.1 hq hqn hgen hlines with hbound | hw
  · exact hbound
  by_cases hd : P ∣ L
  · obtain ⟨hq',hgen',hw'⟩ := triple_generator hP hL hn hd hq hgen hw
    exact triple F P hF hr hP hp hq' hgen' hw'
  exact mixed F P L hF hr hP hp hL (prime_of_line hL hn) hd hq hgen hw

end TernarySeptic
end
