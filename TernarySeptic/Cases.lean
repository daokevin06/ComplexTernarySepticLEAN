import TernarySeptic.Sections
import TernarySeptic.ReducedQuartic
import TernarySeptic.LineFactor

set_option autoImplicit false
set_option warningAsError true

namespace TernarySeptic
open MvPolynomial

theorem rankLE_of_no_apolar_cubic {F : Polynomial} (hF : Septic F)
    (h : ∀ q : Polynomial, Apolar F 3 q → q = 0) : RankLE F 17 := by
  obtain ⟨q, hq, hs⟩ := exists_reduced_apolar_quartic F
  exact reduced_minimal_seventeen (k := 3) (by decide) hF hq hs h

theorem rankLE_of_reduced_apolar_cubic {F q : Polynomial} (hF : Septic F)
    (hq : Apolar F 3 q) (hs : Squarefree q)
    (h : ∀ D : Polynomial, Apolar F 2 D → D = 0) : RankLE F 16 :=
  minimal_reduced_bound (k := 2) (by decide) hF hq hs h (section_choice 3 5 (by decide))

theorem septic_cases {F : Polynomial} (hF : Septic F) :
    RankLE F 17 ∨ HasDoubleLine F ∨ HasRepeatedCubics F := by
  by_cases h : ∃ q : Polynomial, Apolar F 2 q ∧ q ≠ 0
  · by_cases hr : ∃ R : Polynomial, Apolar F 2 R ∧ Squarefree R
    · obtain ⟨R, hR, hs⟩ := hr
      exact Or.inl (rankLE_mono (rankLE_of_reduced_conic hF hR.1 hs hR.2) (by decide))
    refine Or.inr (Or.inl ?_)
    obtain ⟨q, hq, hn⟩ := h
    exact apolar_double_line hq hn (fun R hR hs => hr ⟨R, hR, hs⟩)
  push_neg at h
  by_cases hc : ∃ q : Polynomial, Apolar F 3 q ∧ q ≠ 0
  · by_cases hr : ∃ R : Polynomial, Apolar F 3 R ∧ Squarefree R
    · obtain ⟨R, hR, hs⟩ := hr
      exact Or.inl (rankLE_mono (rankLE_of_reduced_apolar_cubic hF hR hs h) (by decide))
    refine Or.inr (Or.inr ⟨h, hc, ?_⟩)
    obtain ⟨q, hq, hn⟩ := hc
    exact apolar_repeated_cubics hq hn (fun R hR hs => hr ⟨R, hR, hs⟩)
  push_neg at hc
  exact Or.inl (rankLE_of_no_apolar_cubic hF hc)

end TernarySeptic
