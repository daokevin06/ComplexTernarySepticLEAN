import TernarySeptic.DoubleLift
import TernarySeptic.DoubleCorrection
import TernarySeptic.Sections

/-!
# The apolar double-line bound

The smaller binary degree a is at most four. For a = 2, 3, 4 the
respective bounds are 12+4, 15+2, 16+0. A linear relation gives
a reduced apolar conic directly.
-/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 150000

noncomputable section
namespace TernarySeptic
open MvPolynomial
namespace Double

private theorem residual {F L q : Polynomial} {a : ℕ} (hF : Septic F)
    (ha : 2 ≤ a) (ha' : a ≤ 4) (hL : L.IsHomogeneous 1) (hp : Prime L)
    (hf : binary (polar F L) L) (hm : minimal (polar F L) L (a-1))
    (hq : kills (polar F L) a q) (hn : ¬ L ∣ q)
    (hc : a ≤ 3 → ∀ B : Polynomial, B.IsHomogeneous (7-2*a) → pairing F (q*q*B) = 0) :
    RankLE F (a * (8-a)) := by
  obtain ⟨Q,hQ,hnd⟩ := lift_equation ha ha' hL hp hf hm hq hn hc
  obtain ⟨R,hR,hs⟩ := reduced_lift ha ha' hL hp hf hQ hnd
  have hfree := no_base (by omega : 1 ≤ a-1) (by omega) hL hp hf hm
  have hRa : Apolar F (a-1+1) R := by
    rw [show a-1+1 = a by omega]
    exact hR
  have he := base_free_bound (by omega : a-1 ≤ 3) hF hRa hs hfree
    (section_choice _ _ (by omega))
  rwa [show a-1+1 = a by omega, show 7-(a-1) = 8-a by omega] at he

theorem quartic_sixteen {G L : Polynomial} (hG : Septic G)
    (hL : L.IsHomogeneous 1) (hp : Prime L) (hf : binary (polar G L) L)
    (hm : minimal (polar G L) L 3) : RankLE G 16 := by
  have h := quartic_relation hL hp.ne_zero hf
  unfold minimal at h
  push_neg at h
  obtain ⟨q,hq,hn⟩ := h
  exact residual (a := 4) hG (by decide) (by decide) hL hp hf hm hq hn
    (by intro h4
        omega)

private theorem generator {F L : Polynomial} {a : ℕ} (hF : Septic F)
    (ha : 2 ≤ a) (ha' : a ≤ 4) (hL : L.IsHomogeneous 1) (hp : Prime L)
    (hf : binary (polar F L) L) (hm : minimal (polar F L) L (a-1))
    (h : ¬ minimal (polar F L) L a) : RankLE F 17 := by
  unfold minimal at h
  push_neg at h
  obtain ⟨q,hq,hn⟩ := h
  by_cases ht : a ≤ 3
  · obtain ⟨G,hG,hr,he,hc⟩ := correction hF hL hp ha ht hq hn
    have hb : binary (polar G L) L := by
      intro D hD
      rw [he _ (hL.mul hD), hf D hD]
    have hmin : minimal (polar G L) L (a-1) := by
      intro P hP
      apply hm
      refine ⟨hP.1, ?_⟩
      intro T hT
      have hh := hP.1.mul hT
      rw [Nat.add_sub_of_le (by omega : a-1 ≤ 6)] at hh
      rw [← he _ hh, hP.2 T hT]
    have hq' : kills (polar G L) a q := by
      refine ⟨hq.1, ?_⟩
      intro T hT
      have hh := hq.1.mul hT
      rw [Nat.add_sub_of_le (by omega : a ≤ 6)] at hh
      rw [he _ hh, hq.2 T hT]
    have hs := residual hG ha ha' hL hp hb hmin hq' hn (fun _ => hc)
    have hsum := rankLE_add hr hs
    rw [sub_add_cancel] at hsum
    exact rankLE_mono hsum (by interval_cases a <;> decide)
  have he : a = 4 := by omega
  subst a
  exact rankLE_mono (residual hF ha ha' hL hp hf hm hq hn (fun h => (ht h).elim))
    (by decide)

end Double

open Double

theorem rankLE_of_double_line {F L : Polynomial} (hF : Septic F)
    (hL : L.IsHomogeneous 1) (hp : Prime L) (hLL : Apolar F 2 (L*L)) :
    RankLE F 17 := by
  have hf : binary (polar F L) L := by
    intro D hD
    rw [polar_apply, ← mul_assoc]
    exact hLL.2 D hD
  by_cases h1 : minimal (polar F L) L 1
  · by_cases h2 : minimal (polar F L) L 2
    · by_cases h3 : minimal (polar F L) L 3
      · exact rankLE_mono (quartic_sixteen hF hL hp hf h3) (by decide)
      · exact generator (a := 3) hF (by decide) (by decide) hL hp hf h2 h3
    · exact generator (a := 2) hF (by decide) (by decide) hL hp hf h1 h2
  unfold minimal at h1
  push_neg at h1
  obtain ⟨N,hN,hn⟩ := h1
  have hnn : N ≠ 0 := fun e => hn (e.symm ▸ dvd_zero L)
  have hs : Squarefree (L*N) := squarefree_mul_iff.mpr
    ⟨hp.irreducible.isRelPrime_iff_not_dvd.mpr hn, hp.squarefree, squarefree_of_linear hN.1 hnn⟩
  apply rankLE_mono (rankLE_of_reduced_conic hF (hL.mul hN.1) hs ?_) (by decide)
  intro D hD
  rw [mul_assoc]
  exact hN.2 D hD

end TernarySeptic
end
