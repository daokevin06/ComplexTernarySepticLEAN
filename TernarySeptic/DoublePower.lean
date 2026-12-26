import TernarySeptic.DoubleLine
import TernarySeptic.DoubleTangent

/-!
# A double line and one power off the line

If the first binary generator is cubic, the correction costs two powers.
The remaining cubic and quintic are chosen to meet at the point of the
extra power. This keeps the total cost at seventeen.
-/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 180000

noncomputable section
namespace TernarySeptic.Double
open MvPolynomial

private theorem keep {F A : Polynomial} {p : Fin 3 → ℂ} {a : ℕ}
    (ha : a ≤ 7) (hA : Apolar F a A) (hz : eval p A = 0) (c : ℂ) :
    Apolar (F + C c * linearForm p ^ 7) a A := by
  have h := hA.remove ha hz (-c)
  rwa [map_neg, neg_mul, sub_neg_eq_add] at h

private theorem adjust {F L A : Polynomial} {p : Fin 3 → ℂ} {a : ℕ}
    (ha : 2 ≤ a) (ha' : a ≤ 7) (hL : L.IsHomogeneous 1) (he : eval p L ≠ 0)
    (hf : binary (polar F L) L) (hA : Apolar F a A) (c : ℂ) :
    ∃ B : Polynomial, Apolar (F + C c * linearForm p ^ 7) a B ∧ L ∣ B - A := by
  have hpow : Apolar F a (L^a) := by
    refine ⟨by simpa only [one_mul] using hL.pow a, ?_⟩
    intro D hD
    have hh := (hL.pow (a-2)).mul hD
    rw [show 1 * (a-2) + (7-a) = 5 by omega] at hh
    have hsplit : L^a = L * (L * L^(a-2)) := by
      rw [← pow_succ', ← pow_succ', show a-2+1+1 = a by omega]
    rw [hsplit, mul_assoc, mul_assoc]
    exact hf _ hh
  let t := -eval p A / eval p L ^ a
  refine ⟨_, keep ha' (hA.pencil hpow t) ?_ c, ?_⟩
  · rw [map_add, map_mul, eval_C, map_pow, show t = -eval p A / eval p L ^ a from rfl,
      div_mul_cancel₀ _ (pow_ne_zero a he), add_neg_cancel]
  · rw [add_sub_cancel_left]
    exact dvd_mul_of_dvd_right (dvd_pow_self _ (by omega : a ≠ 0)) _

private theorem with_power {F L Q : Polynomial} {p : Fin 3 → ℂ}
    (hF : Septic F) (hL : L.IsHomogeneous 1) (hp : Prime L) (he : eval p L ≠ 0)
    (hf : binary (polar F L) L) (hm : minimal (polar F L) L 2)
    (hQ : Apolar F 3 Q) (hn : ¬ L ∣ Q) (c : ℂ) :
    RankLE (F + C c * linearForm p ^ 7) 15 := by
  obtain ⟨B,hB,hdiv⟩ := adjust (by decide : 2 ≤ 3) (by decide) hL he hf hQ c
  have hnb : ¬ L ∣ B := fun h => hn ((dvd_sub_right h).mp hdiv)
  have hs : Septic (F + C c * linearForm p ^ 7) :=
    IsHomogeneous.add hF (IsHomogeneous.C_mul (seventh_power_septic p) c)
  apply off_line_intersection hs hL hp he hB hnb
  · intro N hN hpn
    refine keep (by decide : 3 ≤ 7) ?_ (by rw [map_mul, hpn, mul_zero]) c
    refine ⟨(hL.pow 2).mul hN, ?_⟩
    intro D hD
    rw [sq, mul_assoc, mul_assoc]
    exact hf _ (hN.mul hD)
  · intro N hN hpn
    refine keep (by decide : 5 ≤ 7) ?_ (by rw [map_mul, hpn, mul_zero]) c
    refine ⟨(hL.pow 4).mul hN, ?_⟩
    intro D hD
    rw [show L^4*N*D = L*(L*(L^2*N*D)) by ring]
    exact hf _ (((hL.pow 2).mul hN).mul hD)
  intro y hy hb hzero
  apply no_base (by decide : 1 ≤ 2) (by decide) hL hp hf hm y hy
  intro A hA ha
  have hAp : Apolar F 5 A := by
    refine ⟨hA, ?_⟩
    intro D hD
    rw [mul_comm]
    exact ha D hD
  obtain ⟨R,hR,hdiv⟩ := adjust (by decide : 2 ≤ 5) (by decide) hL he hf hAp c
  have hz : eval y R = 0 := by
    apply hb _ hR.1
    intro D hD
    rw [mul_comm D R]
    exact hR.2 D hD
  obtain ⟨U,hU⟩ := hdiv
  have eq := congrArg (eval y) hU
  rw [map_sub, map_mul, hz, hzero, zero_mul, zero_sub, neg_eq_zero] at eq
  exact eq

theorem cubic_plus_power {G L : Polynomial} {p : Fin 3 → ℂ}
    (hG : Septic G) (hL : L.IsHomogeneous 1) (hp : Prime L) (he : eval p L ≠ 0)
    (hf : binary (polar G L) L) (hm : minimal (polar G L) L 2)
    (h : ¬ minimal (polar G L) L 3) (c : ℂ) :
    RankLE (G + C c * linearForm p ^ 7) 17 := by
  unfold minimal at h
  push_neg at h
  obtain ⟨q,hq,hn⟩ := h
  obtain ⟨F,hF,hr,heq,hc⟩ :=
    correction hG hL hp (by decide : 2 ≤ 3) (by decide) hq hn
  have hb : binary (polar F L) L := by
    intro D hD
    rw [heq _ (hL.mul hD), hf D hD]
  have hmin : minimal (polar F L) L 2 := by
    intro P hP
    apply hm
    refine ⟨hP.1, ?_⟩
    intro T hT
    rw [← heq _ (hP.1.mul hT), hP.2 T hT]
  have hq' : kills (polar F L) 3 q := by
    refine ⟨hq.1, ?_⟩
    intro T hT
    rw [heq _ (hq.1.mul hT), hq.2 T hT]
  obtain ⟨Q,hQ,hnd⟩ := lift_equation (by decide : 2 ≤ 3) (by decide)
    hL hp hb hmin hq' hn (fun _ => hc)
  have hs := with_power hF hL hp he hb hmin hQ hnd c
  have hsum := rankLE_add hr hs
  rw [← add_assoc, sub_add_cancel] at hsum
  exact hsum

end TernarySeptic.Double
end
