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




-- def hom_codomain [Group S] [Group T]
--   (hom : MonoidHom S T) : (T → Prop) :=
--   fun (t : T) => ∃ (s : S), hom.f s = t

theorem MonoidHom.preserves_inv [instS : Group S] [instT : Group T] (hom : MonoidHom S T) : ∀ s : S, instT.inv (hom.f s) = hom.f (instS.inv s) := by
  intro s
  have h₁ : s * (Group.inv s) = Monoid.e := Group.is_right_inverse s
  have h₂ : hom.f (s * Group.inv s) = Monoid.e := by
    rewrite [h₁]
    exact hom.preserves_e
  have h₃ : hom.f (s * Group.inv s) = (hom.f s) * (hom.f (Group.inv s)) := hom.preserves_mul s (Group.inv s)

  rewrite [h₁] at h₃
  have h₄ : hom.f Monoid.e = Monoid.e := hom.preserves_e
  rewrite [h₄] at h₃
  symm at h₃


  have h₅ := hom.preserves_mul (Group.inv s) s

  have h₆ : Monoid.e = (hom.f s * hom.f (Group.inv s)) := by grind

  have h₇ : Group.inv (hom.f s) * Monoid.e = Group.inv (hom.f s) * (hom.f s * hom.f (Group.inv s)) := by grind


  have : ∀ {a : T}, a * Monoid.e = a := Monoid.is_right_identity _

  rewrite [this] at h₇

  have : ∀ {a : T}, Monoid.e * a = a := Monoid.is_left_identity _

  rewrite [this] at h₇








  rewrite [Group.is_left_inverse] at h₅



  -- exact hom.preserves_inv s

-- TheMathmanProphecies: oh, yeah, you need one of them into e
-- TheMathmanProphecies: yes, here are the steps: where you are: f(s)*f(s^-1) = e_T
-- TheMathmanProphecies: if x times y = identity, then y is inverse of x



def hom_codomain [Group S] [Group T] (hom : MonoidHom S T) (t : T) : Prop :=
  ∃ (s : S), hom.f s = t

def hom_codomain_is_subgroup [s : Group S] [t : Group T] (hom: MonoidHom S T) : Subgroup T := by
  refine ⟨hom_codomain hom, ?_, ?_, ?_⟩
  · simp [hom_codomain]
    /- Monoid.e * s, hom.f s-/
    exists s.e
    exact hom.preserves_e

  · intro a b hmema hmemb
    simp [hom_codomain] at ⊢ hmema hmemb
    obtain ⟨a',prfa⟩ := hmema
    obtain ⟨b',prfb⟩ := hmemb
    exists a' * b'
    have := hom.preserves_mul a' b'
    subst prfa prfb
    exact this
  · intro a hmem
    simp [hom_codomain] at ⊢ hmem
    obtain ⟨a',prfa⟩ := hmem
    exists Group.inv a'


    sorry



-- def instMonoidHomNatList {S : Type} [inh : Inhabited S] : MonoidHom Nat (List S) := by
--   refine ⟨rep2 inh.default , ?_, ?_⟩
--   · intro a b

--     have : Magma.mul a b = a + b := rfl
--     rewrite [this]
--     have : ∀ x y : List S, x * y = x ++ y := by
--       intro x y
--       rfl
--     rewrite [this]
--     clear this

--     induction b with
--     | zero =>
--       simp only [Nat.add_zero]
--       have : rep2 inh.default 0 = [] := rfl
--       rewrite [this]
--       simp

--     | succ b' ih =>
--       replace ih := ih rfl

--       have : rep2 inh.default (b'+1) = rep2 inh.default b' ++ rep2 inh.default 1 := by
--         have : rep2 inh.default 1 = [inh.default] := rfl
--         rewrite [this]
--         conv =>
--           lhs
--           unfold rep2
--         simp
--         sorry
--       rewrite [this]

--       have : rep2 inh.default (a+(b'+1)) = rep2 inh.default (a+b') ++ rep2 inh.default 1 := by sorry
--       rewrite [this]
--       rewrite [ih]
--       simp

--       clear this
--   · rfl
