import TernarySeptic.Secants

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 700000

noncomputable section
namespace TernarySeptic
open MvPolynomial

namespace Secant

def Independent (L P A : Polynomial) : Prop := ∀ c : ℂ, ¬L ∣ A - C c * P

private theorem varying {L P A : Polynomial} (ha : Independent L P A)
    {y : Pt} (hy : eval y P ≠ 0) :
    ¬L ∣ C (eval y P) * A - C (eval y A) * P := by
  intro hd
  have he := dvd_mul_of_dvd_right hd (C (eval y P)⁻¹)
  rw [mul_sub, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul,
    inv_mul_cancel₀ hy, map_one, one_mul] at he
  exact ha _ he

private theorem avoid_with {L P W : Polynomial} (hp : Prime L)
    {ι : Type} [Fintype ι] (A : ι → Polynomial) (ha : ∀ i, Independent L P (A i))
    (hw : ¬L ∣ W) {y : Pt} (hy : eval y P ≠ 0) :
    ∃ x : Pt, eval x L = 0 ∧ eval x W ≠ 0 ∧
    ∀ i, eval y P * eval x (A i) - eval x P * eval y (A i) ≠ 0 := by
  let B (i : ι) := C (eval y P) * A i - C (eval y (A i)) * P
  have hn : ¬L ∣ W * ∏ i, B i := by
    intro h
    obtain ⟨i, _, he⟩ := (hp.dvd_finset_prod_iff B).mp ((hp.dvd_or_dvd h).resolve_left hw)
    exact varying (ha i) hy he
  obtain ⟨x, hx, he⟩ := exists_on_line hp hn
  rw [map_mul, map_prod] at he
  refine ⟨x, hx, (mul_ne_zero_iff.mp he).1, fun i => ?_⟩
  have h := Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp he).2 i (Finset.mem_univ _)
  unfold B at h
  rw [map_sub, map_mul, map_mul, eval_C, eval_C, mul_comm (eval y (A i))] at h
  exact h

private theorem evaluation_test {F L P D : Polynomial}
    (hL : L.IsHomogeneous 1) (hP : Apolar F 4 P)
    (hv : ∀ Q, Apolar F 3 Q → L ∣ Q)
    (hd : D.IsHomogeneous 3) (hj : Apolar F 4 (D * L))
    {x : Pt} (hx : eval x L = 0) (hne : eval x D ≠ 0) :
    ∃ B : Polynomial, Lifts F 4 B x ∧ Independent L P B := by
  obtain ⟨B, hb⟩ := lift_of_vanishing (F := F) (b := 4) (by decide) x (by
    intro Q hQ
    obtain ⟨U, rfl⟩ := hv Q hQ
    rw [map_mul, hx, zero_mul])
  refine ⟨B, hb, ?_⟩
  rintro c ⟨U, hu⟩
  have hh : (B - C c * P).IsHomogeneous 4 := hb.1.sub (hP.1.C_mul c)
  have hu' : B - C c * P = L * homogeneousComponent 3 U := by
    rw [← show homogeneousComponent 4 (L * U) = L * homogeneousComponent 3 U from
      homogeneousComponent_mul_left (by decide : 1 ≤ 4) hL U, ← hu,
      homogeneousComponent_of_mem hh, if_pos rfl]
  have e := congrArg (fun R => pairing F (R * D)) hu'
  change pairing F ((B - C c * P) * D) = pairing F (L * homogeneousComponent 3 U * D) at e
  rw [sub_mul, mul_assoc (C c), ← MvPolynomial.smul_eq_C_mul, map_sub, map_smul,
    hb.2 D hd, hP.2 D hd, smul_zero, sub_zero,
    show L * homogeneousComponent 3 U * D = D * L * homogeneousComponent 3 U by ring,
    hj.2 _ (homogeneousComponent_mem _ _)] at e
  exact hne e

/-- Simultaneous nonvanishing of both endpoint evaluations and any finite
family of nonconstant quartic ratios on the line. -/
theorem choose_chord {F L P D : Polynomial}
    (hL : L.IsHomogeneous 1) (hp : Prime L) (hP : Apolar F 4 P) (hn : ¬L ∣ P)
    (hres : ∀ A, Apolar F 4 A → ∃ c : ℂ, L ∣ A - C c * P)
    (hv : ∀ Q, Apolar F 3 Q → L ∣ Q)
    (hd : D.IsHomogeneous 3) (hj : Apolar F 4 (D * L)) (hdn : ¬L ∣ D)
    {ι : Type} [Fintype ι] (A : ι → Polynomial) (ha : ∀ i, Independent L P (A i)) :
    ∃ (x y : Pt) (R : Polynomial), eval x L = 0 ∧ eval y L = 0 ∧
      eval x P ≠ 0 ∧ eval y P ≠ 0 ∧ R.IsHomogeneous 3 ∧ eval x R ≠ 0 ∧ eval y R ≠ 0 ∧
      (∀ H : Polynomial, H.IsHomogeneous 4 →
        pairing F (R * H) = eval y P * eval x H - eval x P * eval y H) ∧
      ∀ i, eval y P * eval x (A i) - eval x P * eval y (A i) ≠ 0 := by
  classical
  obtain ⟨S, hs⟩ := partial_inverse (contraction (pairing F) 3 4)
  have hn' : ¬L ∣ P * D := fun h => (hp.dvd_or_dvd h).elim hn hdn
  obtain ⟨z, hz, hz'⟩ := exists_on_line hp hn'
  rw [map_mul] at hz'
  obtain ⟨hzp, hzd⟩ := mul_ne_zero_iff.mp hz'
  obtain ⟨B, hb, hi⟩ := evaluation_test hL hP hv hd hj hz hzd
  obtain ⟨y, hy, hy', he⟩ := avoid_with hp (fun _ : Unit => B) (fun _ => hi) hn' hzp
  rw [map_mul] at hy'
  obtain ⟨hyp, hyd⟩ := mul_ne_zero_iff.mp hy'
  have hnz : eval z (row S P z y).val ≠ 0 := by
    rw [← hb.2 _ (row S P z y).property, mul_comm B, row_lift hs hres hz hy B hb.1]
    exact sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp (he ())))
  obtain ⟨H, hH⟩ := polynomial_diagonal S P y
  have hhn : ¬L ∣ H := by
    rintro ⟨U, hU⟩
    exact hnz (by rw [hH, hU, map_mul, hz, zero_mul])
  obtain ⟨T, ht, hi'⟩ := evaluation_test hL hP hv hd hj hy hyd
  let A' : Option ι → Polynomial := fun i => i.elim T A
  have hA' : ∀ i, Independent L P (A' i) := by
    rintro (_ | i)
    · exact hi'
    · exact ha i
  obtain ⟨x, hx, hx', htest⟩ := avoid_with hp A' hA'
    (show ¬L ∣ P * H from fun h => (hp.dvd_or_dvd h).elim hn hhn) hyp
  rw [map_mul] at hx'
  refine ⟨x, y, (row S P x y).val, hx, hy, (mul_ne_zero_iff.mp hx').1, hyp,
    (row S P x y).property, ?_, ?_, row_lift hs hres hx hy, fun i => htest (some i)⟩
  · rw [hH]
    exact (mul_ne_zero_iff.mp hx').2
  · rw [← ht.2 _ (row S P x y).property, mul_comm T, row_lift hs hres hx hy T ht.1]
    exact htest none

end Secant
end TernarySeptic
end
