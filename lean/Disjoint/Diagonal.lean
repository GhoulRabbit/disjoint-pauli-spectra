import Disjoint.Peaks

noncomputable section
open scoped BigOperators ComplexConjugate
open Finset
namespace PauliTiling

def term (f : X → X) (l : Label) (tr : Bool) (x : X) : ℂ :=
  χ l (point f x) * (if tr then sgn (negAt x) else 1)

theorem diagonal (f : X → X) (l : Label) (tr : Bool) :
    amp (psi f) (0,0) l tr = (∑ x, term f l tr x) / 64 := by
  rw [reduce_amp]
  congr 1
  apply sum_congr rfl
  intro x _
  have eqI := Complex.I_sq
  rw [pow_two] at eqI
  cases tr <;> cases he : negAt x <;>
    simp [piece, term, der, z, he, sgn, mul_assoc, eqI]

theorem both_diag {f g : X → X} (hs : Sep f g) {l : Label} (hl : l ≠ trivialLabel) :
    amp (psi f) (0,0) l false * amp (psi g) (0,0) l false = 0 := by
  rw [diagonal, diagonal, div_mul_div_comm]
  suffices (∑ x, term f l false x) * (∑ x, term g l false x) = 0 by
    rw [this, zero_div]
  have h := Equiv.sum_comp (Equiv.ofBijective _ (tiles hs)) (χ l)
  change ∑ v : G, χ l (pairMap f g v) = ∑ u, χ l u at h
  rw [chi_sum hl, Fintype.sum_prod_type] at h
  rw [sum_mul]
  simp_rw [mul_sum]
  simpa [pairMap,chi_plus,term] using h

theorem diag_minus {f : X → X} (full : Full f) {l : Label} (hl : l ≠ trivialLabel) :
    ∃ x, χ l (point f x) = -1 := by
  by_contra! bad
  have t (x : X) := (chi_cases l (point f x)).resolve_right (bad x)
  have v (y : X) : χ l (0,y) = 1 := by
    obtain ⟨a,b,e⟩ := full y
    have h : plus (plus (point f a) (point f b)) (point f (a ^^^ b)) = (0,y) :=
      Prod.ext BitVec.xor_self e
    rw [← h,chi_plus,chi_plus,t,t,t,one_mul,one_mul]
  obtain ⟨⟨x,y⟩,h⟩ := chi_nontriv hl
  have he : plus (point f x) (0,f x ^^^ y) = (x,y) :=
    Prod.ext BitVec.xor_zero (restore _ _)
  rw [← he,chi_plus,t,v] at h
  norm_num at h

theorem twisted_minus {f : X → X} (tw : Twist f negAt) (l : Label) :
    ∃ x, term f l true x = -1 := by
  by_contra! bad
  have t (x : X) (h : negAt x = true) : χ l (point f x) = -1 := by
    apply (chi_cases l (point f x)).resolve_left
    intro e
    apply bad x
    simp [term,e,h,sgn]
  obtain ⟨x,y,he,ha,hb,hc⟩ := tw
  have hu : plus (point f x) (point f y) = point f (x ^^^ y) := Prod.ext rfl he.symm
  have hm := t _ hc
  rw [← hu,chi_plus,t _ ha,t _ hb] at hm
  norm_num at hm

theorem cancelled (w : X → ℂ) (hn : ∀ x, ‖w x‖ = 1) (hp : w 0 = 1)
    (hm : ∃ x, w x = -1) : ‖∑ x, w x‖ < 64 := by
  obtain ⟨x,hx⟩ := hm
  have hne : x ≠ 0 := by
    intro e
    rw [e,hp] at hx
    norm_num at hx
  have hmem : x ∈ (univ : Finset X).erase 0 := mem_erase.mpr ⟨hne,mem_univ _⟩
  rw [← sum_erase_add _ w (mem_univ (0 : X)), ← sum_erase_add _ w hmem,
    add_assoc,hp,hx,neg_add_cancel,add_zero]
  refine lt_of_le_of_lt (norm_sum_le _ _) ?_
  simp only [hn,sum_const,card_erase_of_mem hmem,card_erase_of_mem (mem_univ (0:X)),
    card_univ,cardX]
  norm_num

theorem diagonal_lt {f : X → X} (hz : f 0 = 0) (full : Full f)
    (tw : Twist f negAt) (l : Label) (tr : Bool) (hk : tr = true ∨ l ≠ trivialLabel) :
    ‖amp (psi f) (0,0) l tr‖ < 1 := by
  rw [diagonal,norm_div]
  have hn : ‖(64:ℂ)‖ = 64 := by norm_num
  rw [hn,div_lt_one (by norm_num : (0:ℝ)<64)]
  apply cancelled
  · intro x
    rcases chi_cases l (point f x) with e|e <;> cases tr <;> cases h : negAt x <;>
      simp [term,e,h,sgn]
  · have hp : point f 0 = (0,0) := Prod.ext rfl hz
    unfold term
    rw [hp,chi_zero,signZero]
    cases tr <;> simp [sgn]
  · cases tr
    · obtain ⟨x,hx⟩ := diag_minus full (hk.resolve_left (by decide))
      exact ⟨x,by simp [term,hx]⟩
    · exact twisted_minus tw l

theorem absent {f : X → X} {h : G} (hd : ∀ x, der f h.1 x ≠ h.2) (l : Label) :
    amp (psi f) h l false = 0 := by
  rw [reduce_amp]
  simp [piece,hd]

theorem both_shift {f g : X → X} (hs : Sep f g) {h : G} (hh : h ≠ (0,0)) (l : Label) :
    amp (psi f) h l false * amp (psi g) h l false = 0 := by
  by_cases he : ∃ x, der f h.1 x = h.2
  · obtain ⟨x,hx⟩ := he
    have hne : h.1 ≠ 0 := by
      intro ha
      apply hh
      have e : der f h.1 x = 0 := by
        unfold der
        rw [ha, xz]
        exact BitVec.xor_self
      exact Prod.ext ha (hx.symm.trans e)
    have hd (y : X) : der g h.1 y ≠ h.2 :=
      fun en => hs _ hne x y (hx.trans en.symm)
    rw [absent hd, mul_zero]
  · push_neg at he
    rw [absent he,zero_mul]

end PauliTiling
