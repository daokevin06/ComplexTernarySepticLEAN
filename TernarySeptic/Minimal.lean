import TernarySeptic.Avoidance
import TernarySeptic.Reduction
import TernarySeptic.Pencil

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace TernarySeptic
open MvPolynomial

theorem Apolar.pencil {F q R : Polynomial} {a : ℕ}
    (hq : Apolar F a q) (hR : Apolar F a R) (t : ℂ) :
    Apolar F a (q + C t * R) := by
  refine ⟨hq.1.add (hR.1.C_mul t), ?_⟩
  intro D hD
  rw [add_mul, mul_assoc, ← MvPolynomial.smul_eq_C_mul, map_add, map_smul,
    hq.2 D hD, hR.2 D hD, smul_zero, add_zero]

/-- With a nonempty base locus the reduced equation may be moved to pass
through a point at which none of the finitely many lifts vanishes. -/
theorem choose_reduced_point {F q : Polynomial} {k : ℕ} {y : Fin 3 → ℂ}
    (hk : k ≤ 3) (hq : Apolar F (k + 1) q) (hs : Squarefree q)
    (hy : y ≠ 0) (hb : IsBasePoint (pairing F) k (7 - k) y) :
    ∃ Q : Polynomial, ∃ p : Fin 3 → ℂ, Apolar F (k + 1) Q ∧ Squarefree Q ∧
      eval p Q = 0 ∧ p ≠ 0 ∧
      ∀ R : Polynomial, Lifts F (7 - k) R p →
        ∀ z : Fin 3 → ℂ, z ≠ 0 → IsBasePoint (pairing F) k (7 - k) z → eval z R ≠ 0 := by
  obtain ⟨W, hw, havoid⟩ := avoid_lifts (F := F) hk
  obtain ⟨R, hr, hi⟩ := second_equation hk hs.ne_zero hy hb
  have hx : (X 0 : Polynomial) ≠ 0 := X_ne_zero _
  obtain ⟨t, ht, ht'⟩ := pencil_avoid hs hi (mul_ne_zero hx hw)
  have hex : ∃ p : Fin 3 → ℂ, eval p (q + C t * R) = 0 ∧ eval p (X 0 * W) ≠ 0 := by
    by_contra! h
    exact ht' (dvd_of_vanishes_on_reduced ht h)
  obtain ⟨p, hp, hpx⟩ := hex
  rw [map_mul, eval_X] at hpx
  refine ⟨_, p, hq.pencil hr t, ht, hp, ?_, havoid p (mul_ne_zero_iff.mp hpx).2⟩
  intro he
  exact (mul_ne_zero_iff.mp hpx).1 (congrFun he 0)

/-- The affine family consisting of a lift plus the apolar equations
has no common projective zero. -/
theorem no_common_zero_of_lift {F R : Polynomial} {k : ℕ} (hk : k ≤ 3)
    (hr : ∀ y : Fin 3 → ℂ, y ≠ 0 → IsBasePoint (pairing F) k (7 - k) y → eval y R ≠ 0)
    (y : Fin 3 → ℂ) (hy : y ≠ 0) :
    ∃ A : Polynomial, Apolar F (7 - k) A ∧ eval y (R + A) ≠ 0 := by
  by_cases h : eval y R = 0
  · have hn : ¬IsBasePoint (pairing F) k (7 - k) y := fun hb => hr y hy hb h
    unfold IsBasePoint at hn
    push_neg at hn
    obtain ⟨A, hA, hz, he⟩ := hn
    refine ⟨A, ⟨hA, ?_⟩, ?_⟩
    · rw [show 7 - (7 - k) = k by omega]
      intro D hD
      rw [mul_comm]
      exact hz _ hD
    · rw [map_add, h, zero_add]
      exact he
  · refine ⟨0, ⟨isHomogeneous_zero _ _ _, ?_⟩, ?_⟩
    · intro D _
      rw [zero_mul, map_zero]
    · rw [add_zero]
      exact h

end TernarySeptic
end

noncomputable section
namespace TernarySeptic
open MvPolynomial

/-- Parameterized version of the plane-section problem. The distinguished
point may be zero when there is no extra avoidance condition. -/
def SectionChoice (a b : ℕ) : Prop :=
  ∀ (q : Polynomial) (S : Set Polynomial) (p : Fin 3 → ℂ),
    q.IsHomogeneous a → Squarefree q →
    (∀ R ∈ S, R.IsHomogeneous b) →
    (∀ U ∈ S, ∀ V ∈ S, ∀ c : ℂ, U + C c * (V - U) ∈ S) →
    (∀ x : Fin 3 → ℂ, x ≠ 0 → ∃ R ∈ S, eval x R ≠ 0) →
    ∃ R ∈ S, R ≠ 0 ∧ IsRelPrime q R ∧ (Ideal.span {q, R}).IsRadical ∧
      (p ≠ 0 → eval p R ≠ 0)

private theorem affine_combination {F U V : Polynomial} {b : ℕ} (c : ℂ)
    (hU : U.IsHomogeneous b) (hV : V.IsHomogeneous b)
    (h : ∀ D : Polynomial, D.IsHomogeneous (7 - b) →
      pairing F (V * D) = pairing F (U * D)) :
    (U + C c * (V - U)).IsHomogeneous b ∧
    ∀ D : Polynomial, D.IsHomogeneous (7 - b) →
      pairing F ((U + C c * (V - U)) * D) = pairing F (U * D) := by
  refine ⟨hU.add ((hV.sub hU).C_mul c), ?_⟩
  intro D hD
  rw [add_mul, mul_assoc, sub_mul, ← MvPolynomial.smul_eq_C_mul, map_add,
    map_smul, map_sub, h D hD, sub_self, smul_zero, add_zero]

theorem base_free_bound {F q : Polynomial} {k : ℕ}
    (hk : k ≤ 3) (hF : Septic F) (hq : Apolar F (k + 1) q) (hs : Squarefree q)
    (hfree : ∀ y : Fin 3 → ℂ, y ≠ 0 → ¬ IsBasePoint (pairing F) k (7 - k) y)
    (hchoice : SectionChoice (k + 1) (7 - k)) : RankLE F ((k+1)*(7-k)) := by
  let S := {R : Polynomial | Apolar F (7 - k) R}
  have hS : ∀ U ∈ S, ∀ V ∈ S, ∀ c : ℂ, U + C c * (V - U) ∈ S := by
    intro U hU V hV c
    obtain ⟨hh, he⟩ := affine_combination (F := F) c hU.1 hV.1
      (fun D hD => (hV.2 D hD).trans (hU.2 D hD).symm)
    exact ⟨hh, fun D hD => (he D hD).trans (hU.2 D hD)⟩
  have hz : ∀ x : Fin 3 → ℂ, x ≠ 0 → ∃ R ∈ S, eval x R ≠ 0 := by
    intro x hx
    obtain ⟨R, hR, he⟩ := no_common_zero_of_lift (F := F) (R := 0) hk
      (fun y hy hy' => (hfree y hy hy').elim) x hx
    rw [zero_add] at he
    exact ⟨R, hR, he⟩
  obtain ⟨R, hr, hn, hc, hd, _⟩ := hchoice q S 0 hq.1 hs (fun _ h => h.1) hS hz
  exact rankLE_of_radical_pair hF (by omega) (by omega) (by omega)
    hq.1 hr.1 hs.ne_zero hn hc hd hq.2 hr.2

theorem minimal_reduced_bound {F q : Polynomial} {k : ℕ}
    (hk : k ≤ 3) (hF : Septic F) (hq : Apolar F (k + 1) q) (hs : Squarefree q)
    (hmin : ∀ D : Polynomial, Apolar F k D → D = 0)
    (hchoice : SectionChoice (k + 1) (7 - k)) :
    RankLE F ((k+1)*(7-k) + 1) := by
  by_cases h : ∃ y : Fin 3 → ℂ, y ≠ 0 ∧ IsBasePoint (pairing F) k (7 - k) y
  · obtain ⟨y, hy, hb⟩ := h
    obtain ⟨Q, p, hQ, hsq, hpQ, hp, hav⟩ := choose_reduced_point hk hq hs hy hb
    have hmin' : ∀ D : Polynomial, Apolar F (7 - (7 - k)) D → D = 0 := by
      rw [show 7 - (7 - k) = k by omega]
      exact hmin
    obtain ⟨R, hR⟩ := lift_below_minimal_degree (by omega : 7 - k ≤ 7) hmin' p
    let S := {A : Polynomial | Lifts F (7 - k) A p}
    have hS : ∀ U ∈ S, ∀ V ∈ S, ∀ c : ℂ, U + C c * (V - U) ∈ S := by
      intro U hU V hV c
      obtain ⟨hh, he⟩ := affine_combination (F := F) c hU.1 hV.1
        (fun D hD => (hV.2 D hD).trans (hU.2 D hD).symm)
      exact ⟨hh, fun D hD => (he D hD).trans (hU.2 D hD)⟩
    have hz : ∀ x : Fin 3 → ℂ, x ≠ 0 → ∃ A ∈ S, eval x A ≠ 0 := by
      intro x hx
      obtain ⟨A, hA, he⟩ := no_common_zero_of_lift hk (hav R hR) x hx
      exact ⟨R + A, hR.add_apolar hA, he⟩
    obtain ⟨U, hU, _, hc, hd, hu⟩ := hchoice Q S p hQ.1 hsq (fun _ h => h.1) hS hz
    exact rankLE_after_lift hF (by omega) (by omega) (by omega) hQ hsq.ne_zero hU
      hpQ (hu hp) hc hd
  · push_neg at h
    exact rankLE_mono (base_free_bound hk hF hq hs h hchoice) (Nat.le_succ _)

end TernarySeptic
end
