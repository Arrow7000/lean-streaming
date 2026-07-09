class Magma (M : Type) where
  mul : M → M → M

infixl:70 " * " => Magma.mul

class Semigroup (M : Type) extends Magma M where
  mul_assoc : ∀ a b c : M, (a * b) * c = a * (b * c)

class Monoid (M : Type) extends Semigroup M where
  e : M
  is_left_identity: ∀ a : M, e * a = a
  is_right_identity: ∀ a : M, a * e = a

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



instance {S : Type}
