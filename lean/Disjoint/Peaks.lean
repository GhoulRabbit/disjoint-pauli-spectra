import Disjoint.Six
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Data.Fintype.Pi

/-!
We use unphased Pauli monomials. Multiplying a row by a scalar of
modulus one changes neither of the squared magnitudes below.
-/

noncomputable section
open scoped BigOperators ComplexConjugate
open Finset
namespace PauliTiling

@[simp] theorem zx (x : X) : ((0:X) ^^^ x) = x := BitVec.zero_xor
@[simp] theorem xz (x : X) : (x ^^^ (0:X)) = x := BitVec.xor_zero

def sgn (b : Bool) : ℂ := if b then -1 else 1

def Valid (l : G → Bool) : Prop :=
  l (0,0) = false ∧ ∀ u v, sgn (l (plus u v)) = sgn (l u) * sgn (l v)

abbrev Label := {l : G → Bool // Valid l}

instance labelFin : Fintype Label := by classical exact Fintype.ofFinite _

def trivialLabel : Label := ⟨fun _ => false, by simp [Valid, sgn]⟩

def χ (l : Label) (u : G) : ℂ := sgn (l.val u)

theorem chi_zero (l : Label) : χ l (0,0) = 1 := by
  rw [χ, l.property.1]
  rfl

theorem chi_plus (l : Label) (u v : G) :
    χ l (plus u v) = χ l u * χ l v := l.property.2 u v

theorem chi_cases (l : Label) (u : G) : χ l u = 1 ∨ χ l u = -1 := by
  unfold χ
  cases l.val u <;> simp [sgn]

theorem chi_nontriv {l : Label} (hl : l ≠ trivialLabel) : ∃ u, χ l u = -1 := by
  by_contra! bad
  apply hl
  apply Subtype.ext
  funext u
  have e := bad u
  change l.val u = false
  cases h : l.val u
  · rfl
  · exact False.elim (e (by rw [χ,h]; rfl))

theorem chi_sum {l : Label} (hl : l ≠ trivialLabel) : ∑ u, χ l u = 0 := by
  obtain ⟨u,hu⟩ := chi_nontriv hl
  have inv : Function.Involutive (plus u) :=
    fun v => Prod.ext (restore _ _) (restore _ _)
  let e : G ≃ G := ⟨plus u, plus u, inv, inv⟩
  have h : ∑ v, χ l (plus u v) = ∑ v, χ l v := Equiv.sum_comp e (χ l)
  simp_rw [chi_plus,hu,neg_one_mul,sum_neg_distrib] at h
  have zt : (2:ℂ) * (∑ v, χ l v) = 0 := by
    rw [two_mul, ← neg_eq_iff_add_eq_zero]
    exact h
  exact (mul_eq_zero.mp zt).resolve_left (by norm_num)

def z (x : X) : ℂ := if negAt x then Complex.I else 1

def psi (f : X → X) (u : G) : ℂ := if u.2 = f u.1 then z u.1 / 8 else 0

def amp (v : G → ℂ) (h : G) (l : Label) (tr : Bool) : ℂ :=
  ∑ u : G, χ l u * (if tr then v u else conj (v u)) * v (plus u h)

def unitState (v : G → ℂ) : Prop := ∑ u, ‖v u‖ ^ 2 = 1

theorem norm_z (x : X) : ‖z x‖ = 1 := by
  unfold z
  split <;> simp

theorem unit_psi (f : X → X) : unitState (psi f) := by
  unfold unitState
  rw [Fintype.sum_prod_type]
  calc
    _ = ∑ _x : X, (1 / 8 : ℝ)^2 := by
      apply sum_congr rfl
      intro x _
      rw [sum_eq_single (f x)]
      · simp [psi,norm_z]
      · intro y _ hy
        simp [psi,hy]
      · simp
    _ = 1 := by norm_num [cardX]

def piece (f : X → X) (h : G) (l : Label) (tr : Bool) (x : X) : ℂ :=
  if der f h.1 x = h.2 then
    χ l (point f x) * (if tr then z x else conj (z x)) * z (x ^^^ h.1)
  else 0

theorem reduce_amp (f : X → X) (h : G) (l : Label) (tr : Bool) :
    amp (psi f) h l tr = (∑ x, piece f h l tr x) / 64 := by
  unfold amp
  rw [Fintype.sum_prod_type, div_eq_mul_inv, Finset.sum_mul]
  refine sum_congr rfl ?_
  intro x _
  rw [sum_eq_single (f x)]
  · have he : (f x ^^^ h.2) = f (x ^^^ h.1) ↔ der f h.1 x = h.2 :=
      (switch _ _ _).trans eq_comm
    by_cases hd : der f h.1 x = h.2
    · have hc : conj (8:ℂ) = 8 := by
        exact map_natCast (starRingEnd ℂ) 8
      cases tr <;> simp [piece,psi,point,plus,he.mpr hd,hd,hc] <;> ring
    · simp [piece,psi,plus,mt he.mp hd,hd]
  · intro y _ hy
    simp [psi,hy]
  · simp

theorem piece_le (f : X → X) (h : G) (l : Label) (tr : Bool) (x : X) :
    ‖piece f h l tr x‖ ≤ 1 := by
  unfold piece
  split
  · rcases chi_cases l (point f x) with e|e <;> cases tr <;>
      simp [norm_mul,e,norm_z]
  · simp

theorem miss {f : X → X} (hz : f 0 = 0) (ha : Aperiodic f) {h : G} (hh : h ≠ (0,0)) :
    ∃ x, der f h.1 x ≠ h.2 := by
  by_contra! bad
  have h0 := bad 0
  unfold der at h0
  rw [hz, zx, zx] at h0
  have hn : h.1 ≠ 0 := by
    intro he
    apply hh
    exact Prod.ext he (h0.symm.trans ((congrArg f he).trans hz))
  obtain ⟨x,hx⟩ := ha _ hn
  exact hx ((bad x).trans h0.symm)

theorem shifted_lt {f : X → X} (hz : f 0 = 0) (ha : Aperiodic f)
    {h : G} (hh : h ≠ (0,0)) (l : Label) (tr : Bool) : ‖amp (psi f) h l tr‖ < 1 := by
  rw [reduce_amp,norm_div]
  have hn : ‖(64:ℂ)‖ = 64 := by norm_num
  rw [hn,div_lt_one (by norm_num : (0:ℝ)<64)]
  refine lt_of_le_of_lt (norm_sum_le _ _) ?_
  obtain ⟨x,hx⟩ := miss hz ha hh
  have hh' := sum_lt_sum (s := univ) (fun i _ => piece_le f h l tr i)
    ⟨x,mem_univ _,by simp [piece,hx]⟩
  simpa [cardX] using hh'

end PauliTiling
