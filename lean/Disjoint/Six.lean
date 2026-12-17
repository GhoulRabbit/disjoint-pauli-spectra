import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod

/-! A finite tiling certificate. Only basic arithmetic reduces in the kernel.
The packed tables are included as data, with no external proof oracle. -/

namespace PauliTiling

abbrev X := BitVec 6
abbrev G := X × X

def coord : Fin 64 ≃ X := ⟨fun i => ⟨i⟩, fun x => x.toFin,
  fun _ => rfl, fun _ => rfl⟩

instance xf : Fintype X := Fintype.ofEquiv _ coord

theorem cardX : Fintype.card X = 64 :=
  (Fintype.card_congr coord.symm).trans (Fintype.card_fin 64)

def plus (u v : G) : G := (u.1 ^^^ v.1, u.2 ^^^ v.2)

def point (f : X → X) (x : X) : G := (x, f x)

def der (f : X → X) (a x : X) : X := f x ^^^ f (x ^^^ a)

theorem restore (x y : X) : x ^^^ (x ^^^ y) = y := by
  rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]

theorem switch (a x y : X) : (x ^^^ a) = y ↔ a = (x ^^^ y) := by
  constructor
  · rintro rfl
    exact (restore _ _).symm
  · rintro rfl
    exact restore _ _

def Sep (f g : X → X) : Prop :=
  ∀ a : X, a ≠ 0 → ∀ x y : X, der f a x ≠ der g a y

def Full (f : X → X) : Prop :=
  ∀ v : X, ∃ x y : X, (f x ^^^ f y ^^^ f (x ^^^ y)) = v

def Aperiodic (f : X → X) : Prop :=
  ∀ a : X, a ≠ 0 → ∃ x : X, der f a x ≠ f a

def Twist (f : X → X) (s : X → Bool) : Prop :=
  ∃ x y : X, f (x ^^^ y) = (f x ^^^ f y) ∧
    s x = true ∧ s y = true ∧ s (x ^^^ y) = true

def pairMap (f g : X → X) (t : G) : G := plus (point f t.1) (point g t.2)

theorem tiles {f g : X → X} (hs : Sep f g) : Function.Bijective (pairMap f g) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, rfl⟩
  rintro ⟨x,y⟩ ⟨u,v⟩ h
  change (x ^^^ y, f x ^^^ g y) = (u ^^^ v, f u ^^^ g v) at h
  obtain ⟨h1,h2⟩ := Prod.mk.inj h
  have shuffle {p q r s : X} (hh : (p ^^^ q) = (r ^^^ s)) : (p ^^^ r) = (q ^^^ s) := by
    have a : p = (q ^^^ (r ^^^ s)) := by
      rw [BitVec.xor_comm p q] at hh
      exact (switch _ _ _).mp hh
    rw [a, BitVec.xor_assoc, BitVec.xor_comm r s, BitVec.xor_assoc, BitVec.xor_self,
      BitVec.xor_zero]
  have du := shuffle h1
  have z : (x ^^^ u) = 0 := by
    by_contra hne
    apply hs (x ^^^ u) hne x y
    unfold der
    rw [restore, du, restore]
    exact shuffle h2
  have fx : x = u := (BitVec.xor_right_inj x).mp (z.trans BitVec.xor_self.symm) |>.symm
  have fy : y = v := (BitVec.xor_right_inj y).mp ((du.symm.trans z).trans BitVec.xor_self.symm) |>.symm
  exact Prod.ext fx fy

def row (n : Nat) (x : X) : X := BitVec.ofNat 6 (n >>> (6*x.toNat))

def all64 (p : X → Bool) : Bool :=
  (List.range 64).all fun n => p (BitVec.ofNat 6 n)

theorem all64_spec (p : X → Bool) (h : all64 p = true) (x : X) : p x = true := by
  have hv : x.toNat < 64 := x.toFin.isLt
  have a := List.all_eq_true.mp h x.toNat (List.mem_range.mpr hv)
  have hw : BitVec.ofNat 6 x.toNat = x := by
    rw [BitVec.toNat_eq, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt hv
  exact hw ▸ (show p (BitVec.ofNat 6 x.toNat) = true from a)

def f0 : Nat := 0x6D2DECEBB35E1C39F145DAB48E997D20A545CB5E2DBA1FE27094D409F5993D73069B6FBC398AEF68492840BE70CE0040
def f1 : Nat := 0xF570BF07A0EF9CE81E6618CC26D566464C12437D042BC4F26AAB0BD54F88D85E1C6F9A1D3736311A9B9689F3E5AC7EC0
def diffMask : Nat := 0x44448888888844442424181824241818288228828228822800555500AA0000AA9696696900000000696996960000000048121248842121845A005A005A005A00844821121221488484212184481212481221488484482112005A005A005A005A069090069006069066990000669900004422442211881188A0500A0550A0050A118811884422442224424224244242245050A0A005050A0A2222111111112222096060096009096009600960069006900A0A0505A0A05050181824241818242428144182418228148228822828822882050A50A00A05A050422424424224244260096009900690060000996600009966AA0000AA005555004182281428144182030C30C030C0030C88118811224422445500005500AAAA00003CC300003CC3001441144141144114C300003CC300003C0000F00F0FF00000900606900690900630303030C0C0C0C081814242818142420A05A050050A50A030C0030C030C30C08888444444448888C0C0C0C030303030F00F000000000FF099660000996600002184842112484812003300CC3300CC003300CC00003300CCA500A500A500A500C0300C030C03C0301881811818818118069006900960096000000FF0F00F0000142882418241142800C33C0000C33C00030303030C0C0C0C05050A0A5050A0A000CC0033CC003300488412212112844800000000696996960000000000000001
def signMask : Nat := 0xCFFC3F0C95599A56
def spanX0 : Nat := 0xBBEDFF7DFFBFF3EF3FF3DFBFFBDFEEF37FFEFB7FFDDFDFFEEFEFFDDFDFFCEFEFFBBBBFFDFBBEFFEFDDFFFBDEFFEFC7FF
def spanY0 : Nat := 0xB70BF671ADB5C31D37CF1DF4D76CA9DA2C73D33CF2CB4C32BFCE7AAFCEB9E7DE31AB7EF8E6B8FD9799FEE3BD7CCF867F
def witness0 : Nat := 0x41041082041041041041041041041041041041041041041041041041041041041041041041041041041041041041080
def spanX1 : Nat := 0xBBEDFF7DFFBFF3EF3FF3DFBFFBDFEEF37FFEFB7FFDDFDFFEEFEFFDDFDFFCEFEFFBBBBFFDFBBEFFEFDDFFFBDEFFEFC7FF
def spanY1 : Nat := 0xA7DAF065CC7DD39E35E74D78F32C6ACE7F30E2FD398B8E74977DBBCFAEF6DF3CEFB75FB1DB3AF7C76CBACBCE728F06BF
def witness1 : Nat := 0x41041082041041041041041041041041041041041041041041041041041041041041041041041041041041041041080

def leftGraph : X → X := row f0
def rightGraph : X → X := row f1
def negAt (x : X) : Bool := signMask.testBit x.toNat
def side (a b : X) : Bool := diffMask.testBit (64*a.toNat + b.toNat)

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

theorem separated : Sep leftGraph rightGraph := by
  have L : all64 (fun a => all64 (fun x => side a (der leftGraph a x))) = true := by
    decide +kernel
  have R : all64 (fun a => (a == 0) || all64 (fun y => !side a (der rightGraph a y))) = true := by
    decide +kernel
  intro a ha x y h
  have la := all64_spec _ (all64_spec _ L a) x
  have ra := all64_spec _ R a
  simp only [beq_iff_eq, Bool.or_eq_true] at ra
  have bad := all64_spec _ (ra.resolve_left ha) y
  rw [h] at la
  simp [la] at bad

theorem spans0 : Full leftGraph := by
  have h : all64 (fun v =>
     let x := row spanX0 v
     let y := row spanY0 v
     (leftGraph x ^^^ leftGraph y ^^^ leftGraph (x ^^^ y)) == v) = true := by
    decide +kernel
  intro v
  exact ⟨row spanX0 v, row spanY0 v, beq_iff_eq.mp (all64_spec _ h v)⟩

theorem aperiodic0 : Aperiodic leftGraph := by
  have h : all64 (fun a => (a == 0) || !(der leftGraph a (row witness0 a) == leftGraph a)) = true := by
    decide +kernel
  intro a ha
  have e := all64_spec _ h a
  simp only [beq_iff_eq, Bool.or_eq_true, Bool.not_eq_true] at e
  refine ⟨row witness0 a, ?_⟩
  intro he
  simp [he] at e
  exact ha e

theorem twist0 : Twist leftGraph negAt := by
  refine ⟨1,59,?_⟩
  decide +kernel

theorem origin0 : leftGraph 0 = 0 := by decide +kernel

theorem spans1 : Full rightGraph := by
  have h : all64 (fun v =>
     let x := row spanX1 v
     let y := row spanY1 v
     (rightGraph x ^^^ rightGraph y ^^^ rightGraph (x ^^^ y)) == v) = true := by
    decide +kernel
  intro v
  exact ⟨row spanX1 v, row spanY1 v, beq_iff_eq.mp (all64_spec _ h v)⟩

theorem aperiodic1 : Aperiodic rightGraph := by
  have h : all64 (fun a => (a == 0) || !(der rightGraph a (row witness1 a) == rightGraph a)) = true := by
    decide +kernel
  intro a ha
  have e := all64_spec _ h a
  simp only [beq_iff_eq, Bool.or_eq_true, Bool.not_eq_true] at e
  refine ⟨row witness1 a, ?_⟩
  intro he
  simp [he] at e
  exact ha e

theorem twist1 : Twist rightGraph negAt := by
  refine ⟨1,59,?_⟩
  decide +kernel

theorem origin1 : rightGraph 0 = 0 := by decide +kernel

theorem signZero : negAt 0 = false := by decide +kernel

end PauliTiling
