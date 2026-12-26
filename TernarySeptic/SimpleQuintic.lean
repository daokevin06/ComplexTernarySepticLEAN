import TernarySeptic.SimpleBase

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace TernarySeptic
open MvPolynomial

/-- A reduced apolar cubic with a transverse apolar quintic locally
available at each quintic base point cuts out a rank bound of fifteen. -/
theorem rankLE_of_simple_quintic_base {F q : Polynomial} (hF : Septic F)
    (hq : Apolar F 3 q) (hs : Squarefree q)
    (h : ∀ p : Fin 3 → ℂ, p ≠ 0 → eval p q = 0 → IsBasePoint (pairing F) 2 5 p →
      ∃ A, Apolar F 5 A ∧ ∃ i j,
        eval p (pderiv i q * pderiv j A - pderiv j q * pderiv i A) ≠ 0) :
    RankLE F 15 := by
  classical
  obtain ⟨u, hu, hcover⟩ := finite_projective_base (pairing F) 2 5 (by decide) (by decide)
  let w := u.filter (fun p => eval p q = 0)
  have hc (p : Fin 3 → ℂ) (hp : p ≠ 0) (hpq : eval p q = 0)
      (hb : IsBasePoint (pairing F) 2 5 p) :
      ∃ x ∈ w, ∃ c : ℂ, c ≠ 0 ∧ p = c • x := by
    obtain ⟨x, hx, c, hn, he⟩ := hcover p hp hb
    rw [he, eval_smul_of_homogeneous hq.1] at hpq
    exact ⟨x, Finset.mem_filter.mpr ⟨hx, (mul_eq_zero.mp hpq).resolve_left (pow_ne_zero _ hn)⟩,
      c, hn, he⟩
  have ht (p : w) : ∃ A, Apolar F 5 A ∧
      ∃ i j, SimpleQuarticBase.minor p.val i j q A ≠ 0 := by
    obtain ⟨hp, hz⟩ := Finset.mem_filter.mp p.property
    exact h p.val (hu p.val hp).1 hz (hu p.val hp).2
  obtain ⟨R, hr, hn, htr⟩ :=
    SimpleQuarticBase.second_equation (a := 3) (b := 5) (by decide) (by decide) hq hs w hc ht
  have hcop := coprime_of_transverse hs.ne_zero htr
  exact rankLE_of_radical_pair hF (by decide : 1 ≤ 3) (by decide : 1 ≤ 5) rfl
    hq.1 hr.1 hs.ne_zero hn hcop (radical_of_transverse hq.1 hr.1 hcop htr) hq.2 hr.2

end TernarySeptic
end
