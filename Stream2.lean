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



class Subgroup (M : Type) extends Group M where
  mem : M → Prop
  e_mem : mem e
  mul_closure : ∀ a b, mem a → mem b → mem (a * b)
  inv_closure : ∀ a, mem a → mem (inv a)




instance {G} [instG : Group G] : Subgroup G where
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

theorem inverses_are_unique {M : Type} [Monoid M]
  (a b c: M) (hba : b * a = Monoid.e) (hac : c * a = Monoid.e) : b = c := by sorry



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



def instMonoidHomNatList {S : Type} [inh : Inhabited S] : MonoidHom Nat (List S) := by
  refine ⟨rep2 inh.default , ?_, ?_⟩
  · intro a b

    have : Magma.mul a b = a + b := rfl
    rewrite [this]
    have : ∀ x y : List S, x * y = x ++ y := by
      intro x y
      rfl
    rewrite [this]
    clear this

    induction b with
    | zero =>
      simp only [Nat.add_zero]
      have : rep2 inh.default 0 = [] := rfl
      rewrite [this]
      simp

    | succ b' ih =>
      replace ih := ih rfl

      have : rep2 inh.default (b'+1) = rep2 inh.default b' ++ rep2 inh.default 1 := by
        have : rep2 inh.default 1 = [inh.default] := rfl
        rewrite [this]
        conv =>
          lhs
          unfold rep2




        simp
        sorry
      rewrite [this]

      have : rep2 inh.default (a+(b'+1)) = rep2 inh.default (a+b') ++ rep2 inh.default 1 := by sorry
      rewrite [this]
      rewrite [ih]
      simp

      clear this
  · rfl
