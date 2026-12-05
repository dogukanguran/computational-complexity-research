import BooleanVerification.Semantic

set_option warningAsError true

namespace BooleanVerification

/-- Canonical dense records carry their gate ID in increasing topological order. -/
abbrev Record (ι : Type) := ℕ × Vector ι

def encode {g : ℕ} {ι : Type} (W : Certificate g ι) : List (Record ι) :=
  List.ofFn fun i : Fin g => (i.val, W i)

def decode (g : ℕ) {ι : Type} (records : List (Record ι)) : Option (Certificate g ι) :=
  if size : records.length = g then
    let atGate (i : Fin g) := records.get (i.cast size.symm)
    if (List.ofFn fun i => decide ((atGate i).1 = i.val)).all id then
      some fun i => (atGate i).2
    else none
  else none

theorem decode_encode {g : ℕ} {ι : Type} (W : Certificate g ι) :
    decode g (encode W) = some W := by
  simp [decode, encode, List.all_eq_true]

theorem decoded_id {g : ℕ} {ι : Type} (records : List (Record ι)) (W : Certificate g ι)
    (h : decode g records = some W) :
    ∃ size : records.length = g, ∀ i : Fin g,
      records.get (i.cast size.symm) = (i.val, W i) := by
  unfold decode at h
  split at h
  next size =>
    dsimp only at h
    split at h
    next ids =>
      have hw := Option.some.inj h
      refine ⟨size, fun i => Prod.ext ?_ ?_⟩
      · simpa using (List.all_eq_true.mp ids _ (List.mem_ofFn.mpr ⟨i, rfl⟩))
      · exact congrFun hw i
    next => contradiction
  next => contradiction

def acceptsRecords {n g : ℕ} {ι : Type} [Fintype ι] (C : Circuit n g) (L : Layout n ι)
    (records : List (Record ι)) (zeroOutput : Bool) : Bool :=
  match decode g records with
  | none => false
  | some W => if zeroOutput then acceptsZero C L W else accepts C L W

end BooleanVerification
