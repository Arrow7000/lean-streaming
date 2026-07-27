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


-- 7      : Int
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



-- structure Monoid (s : Type) (op : s → s → s) (identity : s) : Prop where
--   is_assoc {a b c : s} : op (op a b) c = op a (op b c)
--   is_id {a : s} : op a identity = a ∧ op identity a = a






-- structure Monoid (s : Type) (op : s → s → s) : Type where
--   identity : s
--   is_assoc {a b c : s} : op (op a b) c = op a (op b c)
--   is_id {a : s} : op a identity = a ∧ op identity a = a

/-- `identity` is the identity value in the sense that given any value `a`, doing the op on `a` and `identity` always returns `a`, no matter the order of the operands
-/
def IsIdentity (s : Type) (op : s → s → s) (identity : s) : Prop :=
  ∀ {a : s}, op a identity = a ∧ op identity a = a

structure Monoid (s : Type) (op : s → s → s) (identity : s) : Prop where
  is_assoc : ∀ {a b c : s}, op (op a b) c = op a (op b c)
  is_id : IsIdentity s op identity

/-- The identity-agnostic version: `(s, op)` is a monoid for *some* identity.
    Recovers the original, un-indexed meaning of `Monoid`. Note the identity is
    unique when it exists (`identity_unique`), so nothing is lost by hiding it. -/
def IsMonoid (s : Type) (op : s → s → s) : Prop :=
  ∃ identity, Monoid s op identity



-- theorem nat_add_monoid : Monoid Nat (· + ·) :=
--   ⟨
--   0,
--   by sorry,
--   by sorry
--   ⟩


-- if x satisfies is_id, and y also satisfies is_id, then x = y
-- assume you have both x and y.
-- x + y = x (by is_id of y), and x + y = y (by is_id of x).
-- therefore x = y.  qed.


-- def asdfkaf := nat_add_monoid


theorem identity_unique
  : IsIdentity s op id₁ ∧ IsIdentity s op id₂ →
    id₁ = id₂ := by
  intro ⟨p₁, p₂⟩
  unfold IsIdentity at p₁ p₂
  have ha₁ := p₂ (a := id₁) |>.left
  have ha₂ := p₁ (a := id₂) |>.right
  rewrite [ha₁] at ha₂
  -- @TODO: make tactic hover work over extension
  exact ha₂




theorem get_monoid_identity : IsMonoid s op → ∃ id, IsIdentity s op id := by
  intro ⟨e, he⟩
  exact ⟨e, he.is_id⟩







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




-- theorem nats_add_zero_is_id {a : Nat} : Nat.add a 0 = a ∧ Nat.add 0 a = a :=
--   ⟨Nat.add_zero a, Nat.zero_add a⟩


-- theorem nats_add_is_monoid : Monoid Nat Nat.add 0 :=
--   { is_assoc  :=   nats_add_is_assoc,
--     is_id     :=   nats_add_zero_is_id }





















-- Monoid with identity hidden











-- Prove monoid identity unique










-- Get identity from Monoid prop










-- Groups?






-- def HasInverses {s : Type} (op : s → s → s) (id : s) (inv : s → s) : Prop :=
--   ∀ (a : s), op a (inv a) = id ∧ op (inv a) a = id


-- def HasInverses (s : Type) (op : s → s → s) (id : s) : Prop :=
--   IsIdentity s op id ∧ -- @TODO: maybe we can relax this?? if it follows from the right side of the conjunction
--   ∀ (a : s), ∃ (inv_a : s), op a inv_a = id ∧ op inv_a a = id



/-- Every element has a two-sided inverse *relative to* `identity`. This says
    nothing about whether `identity` is genuinely an identity — that is `Monoid`'s
    job (`inverses_do_not_force_identity` shows it can't be inferred here), and
    `Group` supplies it by sharing the same `identity`. -/
def HasInverses (s : Type) (op : s → s → s) (identity : s) : Prop :=
  ∀ (a : s), ∃ (inv_a : s), op a inv_a = identity ∧ op inv_a a = identity




-- /-- @TODO: see if we can prove -/
-- theorem HasInverses.id_is_identity
--   (s : Type)
--   (op : s → s → s) (id : s) (has_inverses : ∀ (a : s), ∃ (inv_a : s), op a inv_a = id ∧ op inv_a a = id) : IsIdentity s op id := by sorry

/-- No: the `IsIdentity` clause is NOT redundant. The two-sided inverse
  condition alone does not force `id` to be an identity, so the theorem above
  is false. Counterexample: the constant operation on `Bool` with `id = false`,
  where every element trivially has an "inverse" but `op true false = false ≠ true`.
-/
theorem inverses_do_not_force_identity :
    ¬ (∀ (s : Type) (op : s → s → s) (id : s),
        (∀ (a : s), ∃ (inv_a : s), op a inv_a = id ∧ op inv_a a = id) →
        IsIdentity s op id) := by
  intro h
  have hid : IsIdentity Bool (fun _ _ => false) false :=
    h Bool (fun _ _ => false) false (fun _ => ⟨false, rfl, rfl⟩)
  exact absurd (hid (a := true)).left (by decide)



def Group (s : Type) (op : s → s → s) (identity : s) : Prop :=
  Monoid s op identity ∧ HasInverses s op identity

/-- Identity-agnostic version, matching `IsMonoid`: `(s, op)` forms a group for
    *some* identity (unique when it exists). -/
def IsGroup (s : Type) (op : s → s → s) : Prop :=
  ∃ identity, Group s op identity


/-- Data-carrying monoid, indexed only over the carrier `s` (so it stays in
    `Type 0`). `op`/`identity` are projectable fields; `is_monoid` carries the
    law as a field, so `MonoidData → Monoid …` is a projection and
    `Monoid … → MonoidData` is just the constructor. -/
structure MonoidData (s : Type) where
  op : s → s → s
  identity : s
  is_monoid : Monoid s op identity


-- structure GroupData where
--   s : Type
--   op : s → s → s
--   identity : s
--   is_monoid : Monoid s op
--   has_inv : HasInverses s op

structure GroupData (s : Type) where
  op : s → s → s
  identity : s
  is_monoid : Monoid s op identity
  has_inv : HasInverses s op identity

-- def Homomorphism : Prop := ∀ {s t sop top}, Group s sop → Group t top

inductive Homomorphism (s t : Type) : Prop
  | mk
    (group_s : IsGroup s sop)
    (group_t : IsGroup t top)
    (f : s → t)
    (h : ∀ (a b : s), f (sop a b) = top (f a) (f b))







def instMonoidEven := Monoid { n : Nat // Even n}













-- Homomorphisms??
