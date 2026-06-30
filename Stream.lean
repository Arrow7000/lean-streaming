import Mathlib

namespace My

-- inductive Option (t : Type)
--   | some (v : t)
--   | none


inductive Option : (t : Type) → Type where
  | none {t : Type} : Option t
  | some : (v : t) → Option t



def opt := Option

def mySome : t → Option t := Option.some



def myNone {t} : Option t := Option.none



-- Int    : Type 0
-- Type 0 : Type 1
-- Type 1 : Type 2


inductive Result (e t : Type 0)
  | ok (v : t)
  | err (v : e)


def Result.map (f : a → b) (res : Result e a) : Result e b :=
  match res with
  | .ok v => .ok (f v)
  | .err e => .err e







inductive Vec : (t : Type) → (n : Nat) → Type
  | z : Vec t 0
  | s : t → Vec t n → Vec t (n+1)


def blaStr3 := Vec String 3


def myVec3 : Vec String 3 :=
  .s ("bye") (.s "hi" (.s "hello" .z))

def dosomethingwithvec3 : Vec String 3 → String
  | .s a (.s b (.s c .z)) => a ++ b ++ c



inductive List (t : Type)
  | nil
  | cons (head : t) (tail : List t)




def List.length (l : List t) : Nat :=
  match l with
  | .nil => 0
  | .cons _ tail => 1 + List.length tail


def myEmptyList : List String := List.nil



def isZero : Nat → Bool
  | .zero => true
  | .succ _n => false






inductive EqNat : Nat → Nat → Prop
  | refl {n : Nat} : EqNat n n
  -- | bad_refl : EqNat a b



theorem empty_list_has_len_0 : EqNat (List.length myEmptyList) 0 := by
  simp [myEmptyList]
  simp [List.length]
  exact .refl















-- Even/Odd





namespace NonMutual

inductive Even : Nat → Prop
  | is_zero : Even 0
  | add_two {n} : Even n → Even (n+2)


inductive Odd : Nat → Prop
  | mk_odd : Even n → Odd (n+1)




theorem two_is_even : Even 2 :=
  -- Even.add_two Even.is_zero
  by
  constructor -- (Even.add_two _)
  constructor -- Even.is_zero






theorem even_plus_even_eq_even : Even a → Even b → Even (a+b) := by
  intro ha hb
  induction hb generalizing a with
  | is_zero =>
    have this := Nat.add_zero a
    rewrite [this]
    exact ha

  | @add_two b hb ih =>
    have ihh := ih ha
    have even_all := Even.add_two ihh
    have add_assoc := Nat.add_assoc a b 2
    rewrite [add_assoc] at even_all
    exact even_all




-- the set
-- binary op on all members of the set

-- ∃ id element => a+id = a && id+a = a
-- binop is associative (a+b)+c = a+(b+c)


-- id is unique
-- proof: assume there are two: id1, and id2.  id1 + id2 = id1, also id1 + id2 = id2.  qed :D


-- Even n
-- (+)



structure Monoid (s : Type) (op : s → s → s) (id : s) : Prop where
  is_assoc {a b c : s} : op (op a b) c = op a (op b c)
  is_id {a : s} : op a id = a ∧ op id a = a





theorem add_one_assoc : (a+b)+1 = a+(b+1) := by
  induction b with
  | zero =>
    rewrite [Nat.add_zero a, Nat.zero_add]
    rfl
  | succ b' ih =>
    rw [Nat.succ_add b']
    rfl







set_option pp.fieldNotation false in
@[simp]
theorem nats_add_is_assoc {a b c : Nat} :
  Nat.add (Nat.add a b) c = Nat.add a (Nat.add b c) := by
  suffices (a+b)+c = a+(b+c) by exact this
  induction c with
  | zero =>
    have abz : (a + b) + 0 = a + b := Nat.add_zero (a + b)
    rewrite [abz]

    have abz' :  b + 0 = b := Nat.add_zero b
    rewrite [abz']
    rfl

  | succ c' ih =>
    -- c = c' + 1
    have aaaa : ((a+b) + c') + 1 = (a+b) + (c'+1) :=
      add_one_assoc (a := a+b) (b := c')

    rewrite [←aaaa] at ⊢

    have bbbb : (b + c') + 1 = b + (c' + 1) :=
      add_one_assoc (a := b) (b := c')

    rewrite [←bbbb]

    have cccc : (a + (b + c')) + 1 = a + (b + c' + 1) :=
      add_one_assoc (a := a) (b := b + c')

    rewrite [←cccc]

    rewrite [←ih]
    rfl




theorem nats_add_zero_is_id {a : Nat} : Nat.add a 0 = a ∧ Nat.add 0 a = a :=
  ⟨Nat.add_zero a, Nat.zero_add a⟩


theorem nats_add_is_monoid : Monoid Nat Nat.add 0 :=
  { is_assoc  :=   nats_add_is_assoc,
    is_id     :=   nats_add_zero_is_id }






















def Even.add (a b : { n // Even n }) : { n' // Even n' } :=
  ⟨a.1 + b.1, even_plus_even_eq_even a.2 b.2 ⟩



/-- Cumbersome to work with subtypes. Probably easier to just make a separate Type for it and then have mappings back to Nat (total) and from Nat (not total, must return an option) -/
theorem evens_add_is_monoid :
  Monoid
    { n // Even n }
    Even.add
    ⟨0, .is_zero⟩ := by sorry

  -- { is_assoc  :=   nats_add_is_assoc,
  --   is_id     :=   nats_add_zero_is_id }








/-- The data-carrying version of Monoid – includes the type, op, and id as contents + along with proofs of adherence to the monoid laws.

For this reason though this must be a `Type 1`, because it contains a `Type 0` -/
structure MonoidData : Type 1 where
  s : Type
  op : s → s → s
  id : s
  is_assoc {a b c : s} : op (op a b) c = op a (op b c)
  is_id {a : s} : op a id = a ∧ op id a = a





/-- The data-carrying version of Monoid, indexed over the carrier type – includes the op, and id as contents + along with proofs of adherence to the monoid laws.

Because this doesn't contain a Type internally, but is only indexed over the carrier type, it can be a regular `Type 0`. -/
structure MonoidData' (s : Type) : Type where
  op : s → s → s
  id : s
  is_assoc {a b c : s} : op (op a b) c = op a (op b c)
  is_id {a : s} : op a id = a ∧ op id a = a







structure Monoid'
  (s : Type)
  (op : s → s → s)
  (is_assoc : ∀ {a b c : s}, op (op a b) c = op a (op b c))
  : Prop where

  -- is_id {a : s} : op a id = a ∧ op id a = a

-- theorem nat_add_is_assoc : ∀ {a b c : s}, op (op a b) c = op a (op b c) := by sorry


theorem nats_add_is_monoid' : Monoid' Nat Nat.add _ := by sorry






def two_is_even : Even 2 := by sorry

def three_is_even : Even 3 := by sorry




def get_the_number : Even n → Nat
  | .is_zero => 0
  | .add_two n _ => n


end NonMutual





namespace Mutual

mutual
inductive Even : Nat → Prop
  | is_zero : Even 0
  | odd_inc : Odd n → Even (n+1)


inductive Odd : Nat → Prop
  | even_inc : Even n → Odd (n+1)
end


end Mutual
