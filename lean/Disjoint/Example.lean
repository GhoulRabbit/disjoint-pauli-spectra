import Disjoint.Diagonal

/-!
A direct pair of twelve-qubit unit vectors. The nonidentity overlap is
zero. Both ordinary and transposed peaks are strictly less than one.
-/

noncomputable section
open scoped BigOperators Classical
open Finset
namespace PauliTiling

abbrev Index := G × Label

def identityRow : Index := ((0,0),trivialLabel)
instance ixNonempty : Nonempty Index := ⟨identityRow⟩

def ordinary (v : G → ℂ) (i : Index) : ℝ :=
  if i = identityRow then 0 else ‖amp v i.1 i.2 false‖ ^ 2

def transposeRow (v : G → ℂ) (i : Index) : ℝ :=
  ‖amp v i.1 i.2 true‖ ^ 2

def C (v w : G → ℂ) : ℝ := ∑ i, ordinary v i * ordinary w i

def peak (v : G → ℂ) : ℝ :=
  univ.sup' univ_nonempty fun i => max (ordinary v i) (transposeRow v i)

def Lambda (v w : G → ℂ) : ℝ := max (peak v) (peak w)

theorem disjoint {f g : X → X} (hs : Sep f g) : C (psi f) (psi g) = 0 := by
  unfold C
  apply sum_eq_zero
  intro i _
  by_cases hi : i = identityRow
  · simp [ordinary,hi]
  · have h : amp (psi f) i.1 i.2 false * amp (psi g) i.1 i.2 false = 0 := by
      by_cases hh : i.1 = (0,0)
      · have hl : i.2 ≠ trivialLabel := fun e => hi (Prod.ext hh e)
        rw [hh]
        exact both_diag hs hl
      · exact both_shift hs hh _
    rcases mul_eq_zero.mp h with he|he <;> simp [ordinary,hi,he]

theorem peak_lt {f : X → X} (hz : f 0 = 0) (full : Full f) (ha : Aperiodic f)
    (tw : Twist f negAt) : peak (psi f) < 1 := by
  unfold peak
  rw [sup'_lt_iff]
  intro i _
  have bound (t : Bool) (good : t = true ∨ i ≠ identityRow) :
      ‖amp (psi f) i.1 i.2 t‖ ^ 2 < 1 := by
    have u : ‖amp (psi f) i.1 i.2 t‖ < 1 := by
      by_cases hh : i.1 = (0,0)
      · rw [hh]
        exact diagonal_lt hz full tw _ _ (good.imp_right (fun h he => h (Prod.ext hh he)))
      · exact shifted_lt hz ha hh _ _
    nlinarith [norm_nonneg (amp (psi f) i.1 i.2 t)]
  apply max_lt
  · unfold ordinary
    split
    · exact zero_lt_one
    · exact bound false (Or.inr (by assumption))
  · exact bound true (Or.inl rfl)

theorem witness :
    unitState (psi leftGraph) ∧ unitState (psi rightGraph) ∧
    C (psi leftGraph) (psi rightGraph) = 0 ∧
    Lambda (psi leftGraph) (psi rightGraph) < 1 :=
  ⟨unit_psi _,unit_psi _,disjoint separated,
   max_lt (peak_lt origin0 spans0 aperiodic0 twist0)
     (peak_lt origin1 spans1 aperiodic1 twist1)⟩

theorem no_positive_constant :
    ¬ ∃ k : ℝ, 0 < k ∧ ∀ v w : G → ℂ, unitState v → unitState w →
      k * (1 - Lambda v w) ^ 2 ≤ C v w := by
  rintro ⟨k,hk,h⟩
  obtain ⟨hv,hw,hc,hp⟩ := witness
  have bad := h _ _ hv hw
  rw [hc] at bad
  exact (not_lt_of_ge bad) (mul_pos hk (pow_pos (sub_pos.mpr hp) 2))

end PauliTiling
