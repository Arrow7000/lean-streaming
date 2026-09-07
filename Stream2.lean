class Magma (M : Type) where
  mul : M → M → M

infixl:70 " * " => Magma.mul

class Semigroup (M : Type) extends Magma M where
  mul_assoc : ∀ a b c : M, (a * b) * c = a * (b * c)

class Monoid (M : Type) extends Semigroup M where
  e : M
  is_left_identity: ∀ a : M, e * a = a
  is_right_identity: ∀ a : M, a * e = a

class Group (M : Type) extends Monoid M where
  inv : M → M
  is_left_inverse : ∀ a : M, (inv a) * a = e
  is_right_inverse : ∀ a : M, a * (inv a) = e



structure Subgroup (G : Type) [Group G] where
  mem : G → Prop
  e_mem : mem Monoid.e
  mul_closure : ∀ a b, mem a → mem b → mem (a * b)
  inv_closure : ∀ a, mem a → mem (Group.inv a)


/- lets us do g ∈ H -/
instance {G : Type} [Group G] : Membership G (Subgroup G) :=
  ⟨ (·.mem) ⟩

/- after this one, h : H can mean h : {g : G // g ∈ H} -/
/- note: this is a 2-element bundle, g:G and proof that g ∈ H ie H.member g -/
instance {G : Type} [Group G] : CoeSort (Subgroup G) Type := ⟨fun H => { g : G // g ∈ H }⟩

theorem Subgroup.elem_ext {G : Type} [Group G] {H : Subgroup G}
  (x y : H) (h : x.val = y.val) : x = y :=
  Subtype.ext h



instance {G : Type} [instG : Group G] (H : Subgroup G) : Group { g : G // g ∈ H } where
  mul a b :=
    ⟨ a.val * b.val,
      H.mul_closure a.val b.val a.property b.property⟩
  e := ⟨ Monoid.e, H.e_mem ⟩
  inv a :=
    ⟨ Group.inv a, H.inv_closure a.val a.property ⟩
  mul_assoc a b c :=
    Subtype.ext (Semigroup.mul_assoc a.val b.val c.val)
  is_left_identity a :=
    Subtype.ext (Monoid.is_left_identity a.val)
  is_right_identity a :=
    Subtype.ext (Monoid.is_right_identity a.val)
  is_left_inverse a :=
    Subtype.ext (Group.is_left_inverse a.val)
  is_right_inverse a :=
    Subtype.ext (Group.is_right_inverse a.val)




def SubgroupIsGroup {G} [Group G] (H : Subgroup G) : Type :=
  Group { g : G // g ∈ H }





-- instance {G : Type} [instG : Group G] (H : Subgroup G) : Group H where
--   mul := fun x y => ⟨x.val * y.val, H.mul_closure x.val y.val x.property y.property⟩
--   e := ⟨Monoid.e, H.e_is_member⟩
--   inv := fun x => ⟨Group.inv x.val, H.inv_closure x.val x.property⟩


-- SubgroupIsGroup H
/- inv := fun x => ⟨Group.inv x.val, H.inv_closure x.val x.property⟩ -/

-- def every_subgroup_is_group [Group G] :
--   (H : Subgroup G) → SubgroupIsGroup H := by
--   intro H
--   simp [SubgroupIsGroup]
--   refine ⟨Group.inv, ?is_left_inverse, ?is_right_inverse⟩
--   ·
--     intro a
--     expose_names

--     -- have := inst.is_left_inverse (M := Subtype H.mem) a


--     obtain ⟨aval,aprf⟩ := a
--     simp at this


--     have : aval = ⟨aval,aprf⟩ := by

--       have := Subtype.ex
--     have := Subgroup.elem_ext _ _ this


--     unfold a
--   sorry


/- this one lets us do: h : H can mean h : {g : G // g ∈ H} -/
/- note: this is a 2-element bundle, g:G and proof that g ∈ H ie H.mem g  -/
-- instance {G : Type} [Group G] : CoeSort (Subgroup G) Type := ⟨fun H => {g : G // g ∈ H}⟩

-- def OfSubgroup {H} [Subgroup H] (h : H)


-- def IsSubgroupMem [Group G] (H : Subgroup G) (g : G) (h : H)





inductive Even : Nat → Prop
  | is_zero : Even 0
  | add_two {n} : Even n → Even (n+2)


inductive Odd : Nat → Prop
  | mk_odd : Even n → Odd (n+1)



-- instance subgroupOfEvenNat : Subgroup Nat where
--   mem := Even
--   e_mem := .is_zero




instance instIdentitySubgroupOfGroup {G} [instG : Group G] : Subgroup G where
  mem := (· = instG.e)
  e_mem := rfl
  mul_closure := fun a b a_is_e b_is_e => by
    rewrite [a_is_e, b_is_e]
    exact instG.is_left_identity instG.e
  inv_closure := fun a hise => by
    subst hise
    have h₁ := instG.is_left_inverse instG.e
    have h₂ := instG.is_left_identity instG.e
    have h₃ : (instG.inv instG.e) * instG.e = (instG.inv instG.e) :=
      instG.is_right_identity (instG.inv instG.e)
    rw [h₁] at h₃
    symm
    exact h₃





theorem left_identity_is_unique {M : Type} [Monoid M]
  (e' : M) (h : ∀ a : M, e' * a = a) : e' = Monoid.e := by
    calc
      e' = e' * Monoid.e :=
        Monoid.is_right_identity e' |>.symm
      _ = Monoid.e := h Monoid.e

theorem right_identity_is_unique {M : Type} [Monoid M]
  (e' : M) (h : ∀ a : M, a * e' = a) : e' = Monoid.e := by
    calc
      e' = Monoid.e * e' :=
        Monoid.is_left_identity e' |>.symm
      _ = Monoid.e := h Monoid.e

theorem Group.inverses_are_unique {M : Type} [Group M]
  (a b c : M) (hba : b * a = Monoid.e) (hac : c * a = Monoid.e) : b = c := by
  have hb : b = Group.inv a := by
    calc
      b = b * Monoid.e := (Monoid.is_right_identity b).symm
      _ = b * (a * Group.inv a) := by rw [← Group.is_right_inverse a]
      _ = (b * a) * Group.inv a := (Semigroup.mul_assoc b a (Group.inv a)).symm
      _ = Group.inv a := by rw [hba, Monoid.is_left_identity]
  have hc : c = Group.inv a := by
    calc
      c = c * Monoid.e := (Monoid.is_right_identity c).symm
      _ = c * (a * Group.inv a) := by rw [← Group.is_right_inverse a]
      _ = (c * a) * Group.inv a := (Semigroup.mul_assoc c a (Group.inv a)).symm
      _ = Group.inv a := by rw [hac, Monoid.is_left_identity]
  rw [hb, hc]



/- End[S] : the monoid of "endofunctions" -/
instance instMonoidEndoFuns {S : Type} : Monoid (S → S) where
  mul := fun f g => f ∘ g
  mul_assoc := by
    intro a b c
    /- f * (g * h) :  x -> f (g (h x))
       (f * g) * h :  x -> (f (g (h x)))
    -/
    rfl
  e := fun x => x
  is_left_identity := fun f => rfl
  is_right_identity := fun f => rfl


-- def identity_of_nat_endo_funs := instMonoidEndoFuns (S := Char) |>.e


/- Free[S] : the free monoid on S -/
set_option pp.fieldNotation false in
instance instMonoidList {S : Type} : Monoid (List S) where
  mul := List.append
  e := List.nil
  mul_assoc := by
    intro a b c
    induction a with
    | nil => rfl
    | cons head tail ih =>
      exact congrArg (fun x => head :: x) ih
  is_left_identity := by
    intro a
    rfl
  is_right_identity := by
    intro a
    induction a with
    | nil => rfl
    | cons head tail ih =>
      unfold List.append
      rewrite [ih]
      rfl

structure MonoidHom (S T : Type) [instS : Monoid S] [instT : Monoid T] where
  f : S → T
  preserves_mul : ∀ a b : S, f (a * b) = (f a) * (f b)
  preserves_e : f instS.e = instT.e

structure MonoidIso (S T : Type) [instS : Monoid S] [instT : Monoid T] where
  hom : MonoidHom S T
  hom' : MonoidHom T S

  left_inv : ∀ s : S, hom'.f (hom.f s) = s
  right_inv : ∀ t : T, hom.f (hom'.f t) = t



instance : Monoid Nat where
  mul a b := a + b
  e := 0
  mul_assoc := Nat.add_assoc
  is_right_identity _ := rfl
  is_left_identity := Nat.zero_add



def instMonoidHomListNat {S : Type} : MonoidHom (List S) Nat := by
  refine ⟨List.length, ?_, ?_⟩
  · intro a b
    have : a * b = a ++ b := rfl
    rewrite [this]
    exact List.length_append
  · rfl




def rep : Nat → List Unit
  | Nat.zero => List.nil
  | Nat.succ n => () :: rep n

def rep2 {S : Type} : (s : S) → Nat → List S
  | _s, 0 => []
  | s, n+1 => s :: (rep2 s n)





theorem MonoidHom.preserves_inv [instS : Group S] [instT : Group T] (hom : MonoidHom S T) : ∀ s : S, instT.inv (hom.f s) = hom.f (instS.inv s) := by
  intro s
  symm
  apply Group.inverses_are_unique (hom.f s) (hom.f (Group.inv s)) (Group.inv (hom.f s))
  · rw [← hom.preserves_mul, Group.is_left_inverse, hom.preserves_e]
  · exact Group.is_left_inverse (hom.f s)




def hom_codomain [Group S] [Group T] (hom : MonoidHom S T) (t : T) : Prop :=
  ∃ (s : S), hom.f s = t

/-- The image of a homomorphism is a subgroup! -/
def imageSubgroup {G H} [g : Group G] [h : Group H] (φ : MonoidHom G H) : Subgroup H := {
  mem := hom_codomain φ
  e_mem := by
    simp [hom_codomain]
    /- Monoid.e * s, hom.f s-/
    exists g.e
    exact φ.preserves_e
  mul_closure := by
    intro a b hmema hmemb
    simp [hom_codomain] at ⊢ hmema hmemb
    obtain ⟨a',prfa⟩ := hmema
    obtain ⟨b',prfb⟩ := hmemb
    exists a' * b'
    have := φ.preserves_mul a' b'
    subst prfa prfb
    exact this
  inv_closure := by
    intro a hmem
    simp [hom_codomain] at ⊢ hmem
    obtain ⟨a',prfa⟩ := hmem
    exists Group.inv a'
    have := φ.preserves_inv a'
    symm
    rewrite [prfa] at this
    exact this
  }


def kernelMember {G H} [Group G] [Group H] (φ : MonoidHom G H) (g : G) : Prop :=
  φ.f g = Monoid.e


/- if h ∈ H : NormalSubgroup G, then g * h * inv(g) ∈   -/
structure NormalSubgroup (G : Type) [Group G] extends Subgroup G where
  conjugate_closure :
    ∀ g h : G, mem h → mem (g * h * Group.inv g)


def kernelIsNormalSubgroup {G H} [instG : Group G] [Group H] (φ : MonoidHom G H) : NormalSubgroup G where

  mem := kernelMember φ

  e_mem := φ.preserves_e

  mul_closure := by
    intro a b amem bmem
    simp [kernelMember] at ⊢ amem bmem
    rw [φ.preserves_mul a b, amem, bmem, Monoid.is_left_identity]

  inv_closure := by
    intro a amem
    /- note: e = a * inv(a) => e = φ(e) = φ(a * inv a) = φ(a) * φ(inv a) -/
    simp [kernelMember] at ⊢ amem
    have h : Monoid.e = (φ.f a) * (φ.f (Group.inv a)) := by
      calc
        Monoid.e = φ.f Monoid.e := φ.preserves_e.symm
        _ = φ.f (a * Group.inv a) := by
          rewrite [Group.is_right_inverse a]
          rfl
        _ = (φ.f a) * φ.f (Group.inv a) := by
          rewrite [φ.preserves_mul]
          rfl


    rw [amem, Monoid.is_left_identity] at h
    exact h.symm

  conjugate_closure := by
    intro g h hkmem
    simp [kernelMember] at ⊢ hkmem
    /-  φ(a*b) = φ(a)*φ(b) -/
    rw [φ.preserves_mul,φ.preserves_mul]
    rw [hkmem]
    rw [Monoid.is_right_identity]
    rw [← φ.preserves_mul]
    rw [Group.is_right_inverse]
    rw [φ.preserves_e]


class Finite (T : Type) where
  elems : List T
  nodup : List.Nodup elems
  complete : ∀ t : T, t ∈ elems


def card (T : Type) [fin : Finite T] : Nat :=
  fin.elems.length

def pow {G : Type} [Monoid G] (g : G) : Nat → G
  | 0 => Monoid.e
  | n + 1 => g * pow g n



def cyclic_subgroup {G : Type} [Group G] [Finite G] (g : G) : Subgroup G where
  mem := fun x => ∃ (k : Nat), pow g k = x
  e_mem := sorry
  mul_closure := sorry
  inv_closure := sorry

instance subgroup_fin_if_group_fin {T : Type} [fin : Finite T] (l : List T) (lnodup : l.Nodup) : Finite {t // t ∈ l} := by
  -- let l' : List { t // t ∈ l } := l.attach
  -- refine ⟨l', ?_, ?_⟩
  -- ·
  --   expose_names
  --   have : l'.Nodup := List.Nodup.sublist (l₂ := fin.elems.attach) ?_ fin.nodup
    sorry




def OrderCandidate {G : Type} [Group G] [Finite G] (g : G) (n : Nat) : Prop :=
  n > 0 ∧ pow g n = Monoid.e


def Order {G : Type} [Group G] [Finite G] (g : G) (n : Nat) : Prop :=
  OrderCandidate g n ∧
  (∀ x, OrderCandidate g x → n ≤ x)

structure IsOrder {G : Type} [Group G] [Finite G] (g : G) (n : Nat) : Prop where
  pow_eq : OrderCandidate g n
  minimal : ∀ m : Nat, OrderCandidate g m → n ≤ m


theorem exists_order {G : Type} [Group G] [Finite G] (g : G) : ∃ n : Nat, IsOrder g n := by sorry




-- def getOrder {G : Type} [Group G] [fin : Finite G] (g : G) : {n // Order g n} :=
--   getOrder' g
--   where
--   getOrder'

def getOrderHelper {G : Type} [Group G] [fin : Finite G] (g : G) (n : Nat) (hlcard : n ≤ card G) : Nat :=
  match n with
  | 0 => getOrderHelper g (currN+1)

  | n'+1 =>
    if h : pow g n = Monoid.e then




theorem getOrder_gets_Order {G : Type} [Group G] [fin : Finite G] : getOrder g = n → Order g n := by sorry


def OrderCandidate2 {G : Type} [Group G] [Finite G] (g : G) (n : Nat) : Prop :=
  n ≤ card G ∧ OrderCandidate g n



theorem order_exists {G : Type} [Group G] [Finite G] (g : G) : ∃ n, OrderCandidate g n := sorry


theorem order_leq_card {G : Type} [Group G] [Finite G] (g : G) :
  ∃ (n : Nat), OrderCandidate g n → n ≤ card G := by sorry




/- [e, g, g^2, g^3, ... , g^(card G)].length = 1 + card G: g^i = g^k with i != k
   if g^i = g^k, multiply by (Group.inv g)^i = (Group.inv g)*(Group.inv g)*...
     g^i * g^k = g^(i+k)
     Monoid.e = (Group.inv g)^i * g^k = g^(k-i)
     Monoid.e = g^(k-i)
-/

theorem fermats_little {G : Type} [Group G] [Finite G] (g : G) : pow g (card G) = Monoid.e := sorry



/-- @TODO: prove that if `Finite G` then `Finite (Subgroup G)`, that would let us remove `[Finite H]` -/
theorem lagranges [Group G] [Finite G] (H : Subgroup G) [Finite H] : ∃ n : Nat, Nat.mul (card H) n = card G := by sorry
