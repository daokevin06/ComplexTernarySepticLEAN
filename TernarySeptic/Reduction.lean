import TernarySeptic.Lifting
import TernarySeptic.Intersection

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace TernarySeptic
open MvPolynomial

theorem rankLE_after_lift {F q R : Polynomial} {a b : ℕ} {p : Fin 3 → ℂ}
    (hF : Septic F) (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a + b = 8)
    (hq : Apolar F a q) (hqn : q ≠ 0) (hR : Lifts F b R p)
    (hpq : eval p q = 0) (hpR : eval p R ≠ 0)
    (hcop : IsRelPrime q R) (hrad : (Ideal.span {q, R}).IsRadical) :
    RankLE F (a * b + 1) := by
  have hn : R ≠ 0 := by
    intro e
    rw [e, map_zero] at hpR
    exact hpR rfl
  let c := (eval p R)⁻¹
  have hG : Septic (F - C c * linearForm p ^ 7) :=
    IsHomogeneous.sub hF (IsHomogeneous.C_mul (seventh_power_septic p) c)
  exact rankLE_restore (rankLE_of_radical_pair hG ha hb hab hq.1 hR.1 hqn hn hcop hrad
    (hq.remove (by omega) hpq c).2 (hR.remove (by omega) hpR).2)

theorem rankLE_seventeen_after_lift {F q R : Polynomial} {a b : ℕ} {p : Fin 3 → ℂ}
    (hF : Septic F) (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a + b = 8)
    (hq : Apolar F a q) (hqn : q ≠ 0) (hR : Lifts F b R p)
    (hpq : eval p q = 0) (hpR : eval p R ≠ 0)
    (hcop : IsRelPrime q R) (hrad : (Ideal.span {q, R}).IsRadical) : RankLE F 17 := by
  apply rankLE_mono (rankLE_after_lift hF ha hb hab hq hqn hR hpq hpR hcop hrad)
  have h : a ≤ 7 := by omega
  have e : b = 8 - a := by omega
  subst b
  interval_cases a <;> decide

/-- The old equations common to two points survive the removal of both
powers. A cubic lifting a difference of two evaluations joins them. -/
theorem two_power_cubic {F R : Polynomial} {p q : Fin 3 → ℂ} {u v : ℂ}
    (hR : R.IsHomogeneous 3) (hp : eval p R ≠ 0) (hq : eval q R ≠ 0)
    (hlift : ∀ D : Polynomial, D.IsHomogeneous 4 →
      pairing F (R * D) = u * eval p D - v * eval q D) :
    Apolar (F - C (u / eval p R) * linearForm p ^ 7 -
      C (-v / eval q R) * linearForm q ^ 7) 3 R := by
  refine ⟨hR, ?_⟩
  intro D hD
  have hd : D.IsHomogeneous 4 := hD
  have hRD : (R * D).IsHomogeneous 7 := hR.mul hd
  rw [pairing_remove _ q _ hRD, pairing_remove _ p _ hRD, hlift D hd, map_mul (eval p) R D, map_mul (eval q) R D,
    ← mul_assoc (u / _), ← mul_assoc (-v / _), div_mul_cancel₀ _ hp, div_mul_cancel₀ _ hq]
  ring

theorem rankLE_seventeen_after_chord {F q r : Polynomial} {p s : Fin 3 → ℂ} {c d : ℂ}
    (hF : Septic F)
    (hq : Apolar (F - C c * linearForm p ^ 7 - C d * linearForm s ^ 7) 3 q)
    (hr : Apolar (F - C c * linearForm p ^ 7 - C d * linearForm s ^ 7) 5 r)
    (hqn : q ≠ 0) (hrn : r ≠ 0) (hcop : IsRelPrime q r)
    (hrad : (Ideal.span {q, r}).IsRadical) : RankLE F 17 := by
  have hG : Septic (F - C c * linearForm p ^ 7 - C d * linearForm s ^ 7) :=
    IsHomogeneous.sub (IsHomogeneous.sub hF (IsHomogeneous.C_mul (seventh_power_septic p) c))
      (IsHomogeneous.C_mul (seventh_power_septic s) d)
  have h : RankLE (F - C c * linearForm p ^ 7 - C d * linearForm s ^ 7) 15 :=
    rankLE_of_radical_pair hG (by decide : 1 ≤ 3) (by decide : 1 ≤ 5) rfl
      hq.1 hr.1 hqn hrn hcop hrad hq.2 hr.2
  exact rankLE_restore (rankLE_restore h)

end TernarySeptic
end
