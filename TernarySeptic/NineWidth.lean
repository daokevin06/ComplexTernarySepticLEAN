import TernarySeptic.RankNineChord
import TernarySeptic.Restriction
import TernarySeptic.QuinticRank
import TernarySeptic.Component

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 700000

noncomputable section
namespace TernarySeptic
open MvPolynomial Module OnePower

theorem rankLE_or_wide {F Q : Polynomial} (hF : Septic F) (hr : middleRank F = 9)
    (h₀ : ∀ D, Apolar F 2 D → D = 0)
    (hQ : Apolar F 3 Q) (hqn : Q ≠ 0)
    (hgen : ∀ A, Apolar F 3 A → ∃ c : ℂ, A = C c * Q)
    (hlines : ∀ L, Prime L → L ∣ Q → L.IsHomogeneous 1) :
    RankLE F 17 ∨ ∀ L, Prime L → L ∣ Q → Wide F L := by
  by_cases hw : ∀ L, Prime L → L ∣ Q → Wide F L
  · exact Or.inr hw
  left
  unfold Wide at hw
  push_neg at hw
  obtain ⟨L,hp,hlq,P,hP,hn,hres⟩ := hw
  have hL := hlines L hp hlq
  have hres' : ∀ A, Apolar F 4 A → ∃ c : ℂ, L ∣ A - C c * P := by
    intro A ha
    obtain ⟨c,hc⟩ := hres A ha
    exact ⟨-c, by simpa only [map_neg, neg_mul, sub_neg_eq_add] using hc⟩
  have hdim := (component_dimension hL hp hP hn).mp hres'
  have h := (contraction (pairing F) 4 3).finrank_range_add_finrank_ker
  rw [contraction_rank_symm, finrank_forms] at h
  change middleRank F + _ = 15 at h
  obtain ⟨D,hd,hj,hdn⟩ :=
    QuinticRank.nontrivial_restriction hr h₀ hL hp.ne_zero (by omega)
  exact rankLE_nine_chord hF hQ hqn hgen hL hp hlq hP hn hres' hd hj hdn

end TernarySeptic
end
