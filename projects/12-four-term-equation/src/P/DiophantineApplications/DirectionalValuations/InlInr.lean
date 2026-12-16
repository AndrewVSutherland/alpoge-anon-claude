import P.DiophantineApplications.DirectionalValuations.FalseNeTrueSide

noncomputable section
namespace Arithmetic.PadicValuationGraphs
open Arithmetic.FourTermSeventhPowers Classical
namespace baseSubalgebra

theorem baseInProof_19 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} (A : GenIndexLocRedData l D)
    (_hF : PairSpaceCondition D) (base : Set F) (T : A.I × PadicAlgCl p → Set F) (hb : base.Finite)
    (hT : ∀ s, (T s).Finite) (j : A.I) : Nonempty (cardCharZero A base T j) :=
  baseInProof_13 A base T hb hT j

section MaxCandidateOrderCondition
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
  {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} {A : GenIndexLocRedData l D}
  {base : Set F} {T : A.I × PadicAlgCl p → Set F} {J : Set A.I}

abbrev IsRelPrimeEncardCondition (P : ∀ j : J, cardCharZero A base T j) : Type := A.V ⊕ Σ j : J, (P j).V

def submoduleInProof_152 (P : ∀ j : J, cardCharZero A base T j) : IsRelPrimeEncardCondition P → DualNumberInProof p (PadicAlgCl p) F D
  | Sum.inl x => A.S x
  | Sum.inr y => (P y.1).S y.2

abbrev etaleCoordinates_4 (P : ∀ j : J, cardCharZero A base T j) : Type := Σ v : IsRelPrimeEncardCondition P, (submoduleInProof_152 P v).Dir

def varAtlas (P : ∀ j : J, cardCharZero A base T j) (e : Σ x, (A.S x).Dir) : etaleCoordinates_4 P := ⟨Sum.inl e.1, e.2⟩

def supIdentity (P : ∀ j : J, cardCharZero A base T j) (j : J) (e : Σ y, ((P j).S y).Dir) : etaleCoordinates_4 P :=
  ⟨Sum.inr ⟨j, e.1⟩, e.2⟩

def etaleCoordinatesPadicAlgCl (P : ∀ j : J, cardCharZero A base T j) : etaleCoordinates_4 P → A.I × PadicAlgCl p
  | ⟨Sum.inl x, d⟩ => ((A.polynomialInProof ⟨x, d⟩).1, 0)
  | ⟨Sum.inr y, d⟩ => (P y.1).src ⟨y.2, d⟩

def EdgeSupIdentityCondition (P : ∀ j : J, cardCharZero A base T j) (e e' : etaleCoordinates_4 P) : Prop :=
  (∃ j a b, (P j).Edge a b ∧ e = supIdentity P j a ∧ e' = supIdentity P j b) ∨
  ∃ j x b, A.polynomialInProof x = (j.1, b) ∧ ((e = varAtlas P x ∧ e' = supIdentity P j ((P j).port b)) ∨
    (e = supIdentity P j ((P j).port b) ∧ e' = varAtlas P x))

def inlInr_111 (P : ∀ j : J, cardCharZero A base T j) : IsRelPrimeEncardCondition P → Prop
  | Sum.inl _ => True
  | Sum.inr y => (P y.1).core y.2

def submoduleDir (P : ∀ j : J, cardCharZero A base T j) : ∀ v : IsRelPrimeEncardCondition P, Bool → (submoduleInProof_152 P v).Dir
  | Sum.inl x, b => (A.two x).choose b
  | Sum.inr y, b => (P y.1).toFunInvFun y.2 b

def elimBound_12 (P : ∀ j : J, cardCharZero A base T j) : ∀ v : IsRelPrimeEncardCondition P, (submoduleInProof_152 P v).Dir
  | Sum.inl x => (A.two x).choose true
  | Sum.inr y => (P y.1).up y.2

def inlInr_144 (P : ∀ j : J, cardCharZero A base T j) (N : ℕ) : IsRelPrimeEncardCondition P → ℕ
  | Sum.inl _ => N
  | Sum.inr y => (P y.1).height y.2

theorem linearIndependentIdentity (P : ∀ j : J, cardCharZero A base T j) (hJImpl : J.Finite)
    (logInProof_154 : ∀ e : Σ x, (A.S x).Dir, A.SubmoduleMatrixCondition_3 ((A.polynomialInProof e).1, 0) ((A.S e.1).w e.2) ∧
      A.drop ((A.polynomialInProof e).1, 0) ((A.S e.1).w e.2) ≤ if A.c (A.polynomialInProof e).1 = 0 then 1 else 0)
    (hres : ∀ e : Σ x, (A.S x).Dir, A.c (A.polynomialInProof e).1 ≠ 0 → MeasureSubgroupEquivCondition (A.S e.1) e.2)
    (transcendentalAlgebraMap_9 : ∀ e : Σ x, (A.S x).Dir, (A.polynomialInProof e).1 ∉ J →
      A.HyperbolicNumberFieldCondition base ((A.polynomialInProof e).1, 0) ((A.S e.1).w e.2))
    (hLamEqZero : ∀ j, A.c j ≠ 0 → j ∈ J)
    (hmarkImpl : ∀ j a, subalgebraInProof (A.c j) a → (∃ g ∈ base, primrecSucc ((A.H j).u a g) ≠ 0) → j ∈ J)
    (hzeroImpl : ∀ g h, D (g / h) ≠ 0 → ∃ i a, subalgebraInProof (A.c i) a ∧ 0 < primrecSucc ((A.H i).u a (g / h)) ∧
      (primrecSucc ((A.H i).u a g) ≠ 0 ∨ primrecSucc ((A.H i).u a h) ≠ 0)) :
    Nonempty (InjInjectiveCatData A base T) := by
  classical
  have := A.finite
  have : Finite J := hJImpl.to_subtype
  have : ∀ j : J, Finite (P j).V := fun j => (P j).finite
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ y : Σ j : J, (P j).V, (P y.1).height y.2 < N := by
    obtain ⟨M, hM⟩ := (Set.finite_range fun y : Σ j : J, (P j).V => (P y.1).height y.2).bddAbove
    exact ⟨M + 1, fun y => Nat.lt_succ_of_le (hM ⟨y, rfl⟩)⟩
  have hsym : ∀ e e', EdgeSupIdentityCondition P e e' → EdgeSupIdentityCondition P e' e := by
    rintro e e' (⟨j, a, b, h, rfl, rfl⟩ | ⟨j, x, b, hx, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
    · exact Or.inl ⟨j, b, a, (P j).symm a b h, rfl, rfl⟩
    · exact Or.inr ⟨j, x, b, hx, Or.inr ⟨rfl, rfl⟩⟩
    · exact Or.inr ⟨j, x, b, hx, Or.inl ⟨rfl, rfl⟩⟩
  let R : IsRelPrimeEncardCondition P → IsRelPrimeEncardCondition P → Prop := fun y z => ∃ d d', EdgeSupIdentityCondition P ⟨y, d⟩ ⟨z, d'⟩
  have hPort : ∀ y z, R y z → R z y := fun y z ⟨d, d', h⟩ => ⟨d', d, hsym _ _ h⟩
  have hRT : ∀ y z, Relation.ReflTransGen R y z → Relation.ReflTransGen R z y := by
    intro y z h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih => exact (Relation.ReflTransGen.single (hPort _ _ hbc)).trans ih
  have hpiece : ∀ (j : J) (y z : (P j).V),
      Relation.ReflTransGen R (Sum.inr ⟨j, y⟩) (Sum.inr ⟨j, z⟩) := by
    intro j y z
    have hl : ∀ y', Relation.ReflTransGen R (Sum.inr ⟨j, ((P j).port true).1⟩) (Sum.inr ⟨j, y'⟩) := by
      intro y'
      exact Relation.ReflTransGen.lift (fun v => (Sum.inr ⟨j, v⟩ : IsRelPrimeEncardCondition P))
        (fun a b ⟨d, d', h⟩ => ⟨d, d', Or.inl ⟨j, ⟨a, d⟩, ⟨b, d'⟩, h, rfl, rfl⟩⟩) _ _ ((P j).conn y')
    exact (hRT _ _ (hl y)).trans (hl z)
  have hDirIdentity : ∀ (x : Σ x, (A.S x).Dir) (j : J) (b : Bool), A.polynomialInProof x = (j.1, b) →
      R (Sum.inl x.1) (Sum.inr ⟨j, ((P j).port b).1⟩) :=
    fun x j b hx => ⟨x.2, ((P j).port b).2, Or.inr ⟨j, x, b, hx, Or.inl ⟨rfl, rfl⟩⟩⟩
  have hEvalIdentity_14 : ∀ e : Σ x, (A.S x).Dir, A.c (A.polynomialInProof e).1 = 0 → (A.polynomialInProof e).2 = true := by
    intro e he
    by_contra hNeInProof
    exact (A.germ e).1.1 (by simpa using hNeInProof) he
  have hRelationEqBy : ∀ x, Relation.ReflTransGen R (Sum.inl A.root) (Sum.inl x) := by
    intro x
    refine Relation.ReflTransGen.lift' (fun v => (Sum.inl v : IsRelPrimeEncardCondition P)) ?_ _ _ (A.conn x)
    rintro y y' ⟨d, d', hdd⟩
    by_cases hi : (A.polynomialInProof ⟨y, d⟩).1 ∈ J
    · have h1 := hDirIdentity ⟨y, d⟩ ⟨_, hi⟩ (A.polynomialInProof ⟨y, d⟩).2 rfl
      have h2 := hDirIdentity ⟨y', d'⟩ ⟨_, hi⟩ (A.polynomialInProof ⟨y', d'⟩).2 (Prod.ext hdd.symm rfl)
      exact (Relation.ReflTransGen.single h1).trans
        ((hpiece _ _ _).trans (Relation.ReflTransGen.single (hPort _ _ h2)))
    · have hc : A.c (A.polynomialInProof ⟨y, d⟩).1 = 0 := by
        by_contra h
        exact hi (hLamEqZero _ h)
      have hc' : A.c (A.polynomialInProof ⟨y', d'⟩).1 = 0 := by rw [← hdd]; exact hc
      have he : A.polynomialInProof ⟨y, d⟩ = A.polynomialInProof ⟨y', d'⟩ := Prod.ext hdd (by rw [hEvalIdentity_14 _ hc, hEvalIdentity_14 _ hc'])
      have hy : y = y' := congrArg Sigma.fst (A.inj he)
      subst hy
      exact Relation.ReflTransGen.refl
  have hconn : ∀ v : IsRelPrimeEncardCondition P, Relation.ReflTransGen R (Sum.inl A.root) v := by
    rintro (x | ⟨j, y⟩)
    · exact hRelationEqBy x
    · obtain ⟨e, he⟩ := A.gEqInl j.1 true (fun h => by cases h)
      exact (hRelationEqBy e.1).trans ((Relation.ReflTransGen.single (hDirIdentity e j true he)).trans (hpiece _ _ _))
  refine ⟨{
    V := IsRelPrimeEncardCondition P
    finite := inferInstance
    root := Sum.inl A.root
    S := submoduleInProof_152 P
    src := etaleCoordinatesPadicAlgCl P
    mvPolynomialEqLam := ?mvPolynomialEqLam
    Edge := EdgeSupIdentityCondition P
    symm := hsym
    kinds := ?kinds
    edge := ?edge
    conn := hconn
    core := inlInr_111 P
    up := elimBound_12 P
    toFunInvFun := submoduleDir P
    height := inlInr_144 P N
    side := ?side
    subCard := ?subCard
    full := ?full
    marks := ?marks }⟩
  case mvPolynomialEqLam =>
    rintro ⟨x | y, d⟩
    · exact ⟨(logInProof_154 ⟨x, d⟩).1, (A.germ ⟨x, d⟩).2,
        (logInProof_154 ⟨x, d⟩).2.trans (by split_ifs <;> norm_num)⟩
    · exact (P y.1).mvPolynomialEqLam ⟨y.2, d⟩
  case kinds =>
    rintro ⟨x | ⟨j, y⟩, d⟩
    · by_cases hi : (A.polynomialInProof ⟨x, d⟩).1 ∈ J
      · exact Or.inl ⟨supIdentity P ⟨_, hi⟩ ((P ⟨_, hi⟩).port (A.polynomialInProof ⟨x, d⟩).2),
          Or.inr ⟨⟨_, hi⟩, ⟨x, d⟩, (A.polynomialInProof ⟨x, d⟩).2, rfl, Or.inl ⟨rfl, rfl⟩⟩⟩
      · exact Or.inr (Or.inl (transcendentalAlgebraMap_9 ⟨x, d⟩ hi))
    · rcases (P j).kinds ⟨y, d⟩ with ⟨e', heImpl⟩ | ⟨b, hb, he⟩ | hf | hE
      · exact Or.inl ⟨supIdentity P j e', Or.inl ⟨j, ⟨y, d⟩, e', heImpl, rfl, rfl⟩⟩
      · obtain ⟨e, hae⟩ := A.gEqInl j.1 b hb
        refine Or.inl ⟨varAtlas P e, Or.inr ⟨j, e, b, hae, Or.inr ⟨?_, rfl⟩⟩⟩
        show supIdentity P j ⟨y, d⟩ = supIdentity P j ((P j).port b)
        rw [he]
      · exact Or.inr (Or.inl hf)
      · exact Or.inr (Or.inr hE)
  case edge =>
    rintro e e' (⟨j, a, b, h, rfl, rfl⟩ | ⟨j, x, b, hx, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
    · exact (P j).edge a b h
    · have hs : etaleCoordinatesPadicAlgCl P (varAtlas P x) = (j.1, 0) := by
        show ((A.polynomialInProof x).1, 0) = _
        rw [hx]
      have hs' : etaleCoordinatesPadicAlgCl P (supIdentity P j ((P j).port b)) = (j.1, 0) := (P j).hSrcIdentity b
      have hg := (A.germ x).1
      rw [hx] at hg
      refine ⟨hs.trans hs'.symm, ?_⟩
      rw [hs]
      exact (P j).link b hg.1 _ hg
    · have hs : etaleCoordinatesPadicAlgCl P (varAtlas P x) = (j.1, 0) := by
        show ((A.polynomialInProof x).1, 0) = _
        rw [hx]
      have hs' : etaleCoordinatesPadicAlgCl P (supIdentity P j ((P j).port b)) = (j.1, 0) := (P j).hSrcIdentity b
      have hg := (A.germ x).1
      rw [hx] at hg
      refine ⟨hs'.trans hs.symm, ?_⟩
      rw [hs']
      exact lenInProof_7 ((P j).link b hg.1 _ hg)
  case side =>
    rintro e e' (⟨j, a, b, h, rfl, rfl⟩ | ⟨j, x, b, hx, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
    · exact (P j).side a b h
    · have hg := (A.germ x).1
      rw [hx] at hg
      rcases (P j).hNeInProof_4 b hg.1 with ⟨hnc, hupImpl⟩ | ⟨hc, hcoImpl, -, -, -⟩
      · exact Or.inl ⟨hnc, hupImpl, hN ⟨j, ((P j).port b).1⟩⟩
      · have hc' : A.c (A.polynomialInProof x).1 ≠ 0 := by rw [hx]; exact hc
        have hd := (logInProof_154 x).2
        simp only [hc', ↓reduceIte] at hd
        exact Or.inr (Or.inr ⟨trivial, hcoImpl, hres x hc', hd, (A.two x.1).choose_spec x.2 hc'⟩)
    · have hg := (A.germ x).1
      rw [hx] at hg
      rcases (P j).hNeInProof_4 b hg.1 with ⟨hnc, hupImpl⟩ | ⟨-, hcoImpl, hr, hd, ht⟩
      · exact Or.inr (Or.inl ⟨hnc, hupImpl⟩)
      · have hs' : etaleCoordinatesPadicAlgCl P (supIdentity P j ((P j).port b)) = (j.1, 0) := (P j).hSrcIdentity b
        refine Or.inr (Or.inr ⟨hcoImpl, trivial, hr, ?_, ht⟩)
        rw [hs']
        exact hd
  case subCard =>
    rintro (x | ⟨j, y⟩) hx
    · exact absurd trivial hx
    · exact (P j).subCard y hx
  case full =>
    intro g hg h hh hD
    obtain ⟨i, a, ha, hpos, aMemB⟩ := hzeroImpl g h hD
    have hi : i ∈ J := hmarkImpl i a ha (aMemB.elim (fun h1 => ⟨g, hg, h1⟩) (fun h1 => ⟨h, hh, h1⟩))
    obtain ⟨x, d, hlt⟩ := (P ⟨i, hi⟩).full g hg h hh a ha hpos
    exact ⟨Sum.inr ⟨⟨i, hi⟩, x⟩, d, hlt⟩
  case marks =>
    intro i a ha hz
    have hi := hmarkImpl i a ha hz
    obtain ⟨e, hs, hE⟩ := (P ⟨i, hi⟩).marks a ha hz
    exact ⟨supIdentity P ⟨i, hi⟩ e, hs, hE⟩

end MaxCandidateOrderCondition

theorem baseSubalgebra_2 : OverBaseCondition := by
  intro p _ F _ _ D l A hF base T hb hT
  classical
  let J : Set A.I := {j | A.c j ≠ 0 ∨ ∃ a, subalgebraInProof (A.c j) a ∧ ∃ g ∈ base, primrecSucc ((A.H j).u a g) ≠ 0}
  have hP : ∀ j : J, Nonempty (cardCharZero A base T j) := fun j => baseInProof_19 A hF base T hb hT j
  refine linearIndependentIdentity (J := J) (fun j => Classical.choice (hP j)) (subalgebraDistinct_5 A base hb)
    (fun e => dropIdentity A _ _ _ (A.germ e).1) (fun e hc => polynomialGerm A e hc) ?_
    (fun j h => Or.inl h) (fun j a ha hz => Or.inr ⟨a, ha, hz⟩) (fun g h hD => subalgebraLtPrimrecSucc A hF g h hD)
  intro e he
  have hc : A.c (A.polynomialInProof e).1 = 0 := by
    by_contra h
    exact he (Or.inl h)
  have hz : ∀ a, subalgebraInProof (A.c (A.polynomialInProof e).1) a → ∀ g ∈ base, primrecSucc ((A.H (A.polynomialInProof e).1).u a g) = 0 := by
    intro a ha g hg
    by_contra h
    exact he (Or.inr ⟨a, ha, g, hg, h⟩)
  have hg := (A.germ e).1
  have hb' : (A.polynomialInProof e).2 = true := by
    by_contra hNeInProof
    exact hg.1 (by simpa using hNeInProof) hc
  rw [hb'] at hg
  exact baseInProof_17 A base _ hc hz _ hg

end baseSubalgebra

theorem baseSubalgebra : OverBaseCondition := by
  exact baseSubalgebra.baseSubalgebra_2

end Arithmetic.PadicValuationGraphs
