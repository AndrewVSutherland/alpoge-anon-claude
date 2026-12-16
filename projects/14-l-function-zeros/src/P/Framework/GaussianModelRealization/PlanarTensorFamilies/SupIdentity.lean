module

public import P.Framework.GaussianModelRealization.PlanarTensorFamilies.MvPolynomialMatrixLoc

@[expose] public section

open Finset
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.mvPolynomialMatrix
variable {A ι P : Type} [Fintype ι] [Fintype P]

open Classical in
def supIdentity (a : ι → mvPolynomialMatrix A) (i : ι) (y : ∀ l, (a i).X l) : ∀ o, (detEqFromCols a).X o :=
  Option.rec i fun p =>
    Function.update (fun j (l : (a j).L) => (none : Option ((a j).X l))) i (fun l => some (y l))
      p.1 p.2

section emb
variable {a : ι → mvPolynomialMatrix A} {i j : ι} (y : ∀ l, (a i).X l)

open Classical in
theorem supIdentityIdentity_4 (l) : supIdentity a i y (some ⟨i, l⟩) = some (y l) := by
  simp [supIdentity]; rfl

open Classical in
theorem supIdentityEqNone (h : j ≠ i) (l) : supIdentity a i y (some ⟨j, l⟩) = none := by
  simp [supIdentity, Function.update_of_ne h]; rfl

theorem iffSupIdentity {z : ∀ o, (detEqFromCols a).X o} : z = supIdentity a i y ↔
    z none = i ∧ (∀ j l, j ≠ i → z (some ⟨j, l⟩) = none) ∧ ∀ l, z (some ⟨i, l⟩) = some (y l) := by
  refine ⟨by rintro rfl; exact ⟨rfl, fun j l h => supIdentityEqNone y h l, supIdentityIdentity_4 y⟩, fun ⟨h0, h1, h2⟩ => ?_⟩
  funext o
  rcases o with _ | ⟨j, l⟩
  · exact h0
  rcases eq_or_ne j i with rfl | h
  · rw [h2, supIdentityIdentity_4]
  · rw [h1 j l h, supIdentityEqNone y h]

theorem injectiveSupIdentity : Function.Injective (supIdentity a i) := by
  exact fun y y' h => funext fun l =>
    Option.some_injective _ ((supIdentityIdentity_4 y l).symm.trans ((congrFun h _).trans (supIdentityIdentity_4 y' l)))

theorem supIdentityIdentity_3 : (detEqFromCols a).supportLeUniv (supIdentity a i y) = (a i).supportLeUniv y := by
  show ∑ o : Option (Σ j, (a j).L), (detEqFromCols a).wt o (supIdentity a i y o) + 0 = _
  rw [Fintype.sum_option, Fintype.sum_sigma, sum_eq_single i (fun j _ h => sum_eq_zero fun l _ =>
    (congrArg ((detEqFromCols a).wt _) (supIdentityEqNone y h l)).trans rfl) (by simp), add_zero, add_comm]
  exact congrArg₂ (· + ·)
    (sum_congr rfl fun l _ => (congrArg ((detEqFromCols a).wt _) (supIdentityIdentity_4 y l)).trans rfl) rfl
end emb

theorem supIdentityIdentity_2 (a : ι → mvPolynomialMatrix A) (ω : ι × A) (z) :
    (detEqFromCols a).T ω z = ∑ y, aevalIdentity_3 (z = supIdentity a ω.1 y) * (a ω.1).T ω.2 y := by
  simp only [iffSupIdentity, aevalIdentityIdentity_4, mul_assoc]
  simp only [detEqFromCols, kroneckerMapTraceEnd.recInProof, aevalIdentityIdentity_5, mul_sum]

theorem supIdentityIdentity_10 (a : ι → mvPolynomialMatrix A) (i : ι) (ω : A) (y) :
    (detEqFromCols a).T (i, ω) (supIdentity a i y) = (a i).T ω y := by
  rw [supIdentityIdentity_2]; simp only [injectiveSupIdentity.eq_iff, aevalIdentityIdentity_7]

theorem strictMonoEqValuation {a : ι → mvPolynomialMatrix A} {ω : ι × A} {z} (h : (detEqFromCols a).T ω z ≠ 0) :
    ∃ y, z = supIdentity a ω.1 y := by
  rw [supIdentityIdentity_2] at h
  obtain ⟨y, -, hy⟩ := exists_ne_zero_of_sum_ne_zero h
  exact ⟨y, aevalIdentityIffP.1 (left_ne_zero_of_mul hy)⟩

theorem valueEqZero_88 {a : ι → mvPolynomialMatrix A} {ω : ι × A} {z : ∀ o, (detEqFromCols a).X o} (h : z none ≠ ω.1) :
    (detEqFromCols a).T ω z = 0 := by
  exact if_neg h

theorem sumIdentity_91 [Fintype A] (a : ι → mvPolynomialMatrix A) (f : ι × A → ℚ) (z : ∀ o, (detEqFromCols a).X o) :
    ∑ α, f α * (detEqFromCols a).T α z = ∑ ω, f (z none, ω) * (detEqFromCols a).T (z none, ω) z := by
  rw [Fintype.sum_prod_type]
  exact Finset.sum_eq_single (show ι from z none) (fun b _ hb => sum_eq_zero fun ω _ => by
    rw [valueEqZero_88 (ω := (b, ω)) (Ne.symm hb), mul_zero]) fun h => absurd (mem_univ _) h

theorem supIdentityMembership (a : ι → mvPolynomialMatrix A) (i : ι) :
    (fun z y => aevalIdentity_3 (z = supIdentity a i y)) ∈ submonoidInProof_11 (detEqFromCols a).X (a i).X (detEqFromCols a).d (a i).d := by
  refine aevalIdentityMemSubmonoid (detEqFromCols a).d (fun o z y => z o = supIdentity a i y o) (fun o x₁ x₂ y₁ y₂ h h' => ?_)
    fun _ _ => funext_iff
  have : supIdentity a i y₁ o = supIdentity a i y₂ o := by
    rcases o with _ | ⟨j, l⟩
    · rfl
    rcases eq_or_ne j i with rfl | hj
    · rw [supIdentityIdentity_4, supIdentityIdentity_4, h' l rfl]
    · rw [supIdentityEqNone _ hj, supIdentityEqNone _ hj]
  dsimp only
  rw [h o rfl, this]

theorem comapSubmoduleLoc (a : ι → mvPolynomialMatrix A) (i : ι) : ((detEqFromCols a).comapSubmodule (Prod.mk i)).Loc (a i) := by
  exact ⟨_, supIdentityMembership a i, fun ω z => supIdentityIdentity_2 a (i, ω) z, fun ω z y _ h => by
    obtain rfl := aevalIdentityIffP.1 h; exact (supIdentityIdentity_3 y).le⟩

theorem locComapSubmodule_2 (a : ι → mvPolynomialMatrix A) (i : ι) : (a i).Loc ((detEqFromCols a).comapSubmodule (Prod.mk i)) := by
  refine Loc.locInProof_5 (P := fun _ => ∀ l, (a i).X l) (fun _ => supIdentity a i) (fun ω => (a i).T ω)
    (fun ω => supIdentityIdentity_2 a (i, ω)) (submonoidMembership_3 (supIdentityMembership a i)) (fun ω x => ?_) fun ω x y _ h => ?_
  · simp only [injectiveSupIdentity.eq_iff, aevalIdentityIdentity_8]
  · obtain rfl := injectiveSupIdentity (aevalIdentityIffP.1 h); exact (supIdentityIdentity_3 _).ge

theorem Loc.locInProof_28 {a : ι → mvPolynomialMatrix A} {e : mvPolynomialMatrix (ι × A)} (n : ∀ i, (∀ l, (a i).X l) → ∀ l, e.X l)
    (hT : ∀ ω x, e.T ω x = ∑ y, aevalIdentity_3 (x = n ω.1 y) * (a ω.1).T ω.2 y)
    (hw : ∀ i y, e.supportLeUniv (n i y) ≤ (a i).supportLeUniv y)
    {J : Type} [Finite J] (z : J → EuclideanPlane) (R : J → (∀ l, e.X l) → (∀ o, (detEqFromCols a).X o) → Prop)
    (hR : ∀ j, ProdCoeSortCondition e.d (detEqFromCols a).d (z j) (R j))
    (h : ∀ i y x, (∀ j, R j x (supIdentity a i y)) ↔ x = n i y) :
    e.Loc (detEqFromCols a) := by
  refine Loc.locInProof_5 (P := fun ω => ∀ l, (a ω.1).X l) (fun ω => supIdentity a ω.1) (fun ω => (a ω.1).T ω.2)
    (supIdentityIdentity_2 a) (aevalIdentityMemSubmonoid z R hR fun _ _ => Iff.rfl) (fun ω x => ?_) fun ω x y _ hK => ?_
  · rw [hT]; simp only [h]
  · obtain rfl := (h _ _ _).1 (aevalIdentityIffP.1 hK); exact (hw _ y).trans (supIdentityIdentity_3 y).ge

theorem comapSubmoduleGt (a : ι → mvPolynomialMatrix A) (g : P → ι) :
    ((detEqFromCols a).comapSubmodule (Prod.map g id)).Loc (detEqFromCols fun p => a (g p)) := by
  refine Loc.locInProof_28 (fun p => supIdentity a (g p)) (fun ω => supIdentityIdentity_2 a _) (fun p y => (supIdentityIdentity_3 y).le)
    (fun j : Option ((Σ p, (a (g p)).L) ⊕ Σ i, (a i).L) =>
      j.elim 0 (Sum.elim (fun q => (a (g q.1)).d q.2) fun q => (a q.1).d q.2))
    (fun j x z => match j with
      | none => x none = g (z none)
      | some (.inl q) => z (some q) = none ∨ x (some ⟨g q.1, q.2⟩) = z (some q)
      | some (.inr q) =>
        x (some q) = none ∨ ∃ p l, (⟨g p, l⟩ : Σ i, (a i).L) = q ∧ z (some ⟨p, l⟩) ≠ none)
    ?_ fun p y x => ?_
  · rintro (_ | ⟨p, l⟩ | ⟨i, l⟩) x₁ x₂ z₁ z₂ hx hz <;> dsimp only
    · rw [hx none rfl, hz none rfl]
    · rw [hz (some ⟨p, l⟩) rfl, hx (some ⟨g p, l⟩) rfl]
    · rw [hx (some ⟨i, l⟩) rfl]
      exact propext (or_congr_right (exists_congr fun p => exists_congr fun l' =>
        and_congr_right fun h => by cases h; rw [hz (some ⟨p, l'⟩) rfl]))
  refine Iff.trans ?_ (iffSupIdentity (z := x) y).symm
  refine ⟨fun H => ⟨H none, fun i l hi => ?_, fun l => ?_⟩, fun ⟨h0, h1, h2⟩ => ?_⟩
  · obtain h | ⟨q, l', he, hn⟩ := H (some (.inr ⟨i, l⟩))
    · exact h
    rcases eq_or_ne q p with rfl | hq
    · exact absurd (congrArg Sigma.fst he).symm hi
    · exact absurd (supIdentityEqNone (a := fun p => a (g p)) y hq l') hn
  · obtain h | h := H (some (.inl ⟨p, l⟩)) <;> rw [supIdentityIdentity_4] at h
    · exact absurd h (Option.some_ne_none _)
    · exact h
  rintro (_ | ⟨q, l⟩ | ⟨i, l⟩)
  · exact h0
  · rcases eq_or_ne q p with rfl | hq
    · exact Or.inr (by rw [supIdentityIdentity_4]; exact h2 l)
    · exact Or.inl (supIdentityEqNone (a := fun p => a (g p)) y hq l)
  · by_cases hi : i = g p
    · subst hi; exact Or.inr ⟨p, l, rfl, by rw [supIdentityIdentity_4]; exact Option.some_ne_none _⟩
    · exact Or.inl (h1 i l hi)

open Classical in
private def comapEqValuation {Y Y' : Type} (B : Y → Y' → ℚ) (Q : Y × Y' → Prop) : ℚ :=
  if h : ∃ p, Q p then B h.choose.1 h.choose.2 else 0

private def PropextCondition_2 (a : ι → mvPolynomialMatrix A) (i : ι) (z : EuclideanPlane) (x : ∀ o, (detEqFromCols a).X o) : Prop :=
  (z = 0 → x none = i) ∧ ∀ l, (a i).d l = z → x (some ⟨i, l⟩) ≠ none

private def PropextCondition (a : ι → mvPolynomialMatrix A) (i : ι) (z : EuclideanPlane) (x : ∀ o, (detEqFromCols a).X o) (y : ∀ l, (a i).X l) :
    Prop :=
  ∀ l, (a i).d l = z → x (some ⟨i, l⟩) = some (y l)

private def PropextCondition_3 (a : ι → mvPolynomialMatrix A) (i : ι) (z : EuclideanPlane) (x : ∀ o, (detEqFromCols a).X o) : Prop :=
  ∀ l, (a i).d l = z → x (some ⟨i, l⟩) = none

private def aevalIdentityPropextCondition (a a' : ι → mvPolynomialMatrix A) (i : ι)
    (B : (∀ l, (a i).X l) → (∀ l, (a' i).X l) → ℚ) (z : EuclideanPlane)
    (x : ∀ o, (detEqFromCols a).X o) (x' : ∀ o, (detEqFromCols a').X o) : ℚ :=
  aevalIdentity_3 (PropextCondition_2 a' i z x') * comapEqValuation B (fun p => PropextCondition a i z x p.1 ∧ PropextCondition a' i z x' p.2) +
    aevalIdentity_3 (¬PropextCondition_2 a' i z x') * aevalIdentity_3 (PropextCondition_3 a i z x)

section factor
variable {a a' : ι → mvPolynomialMatrix A} {i : ι} {B : (∀ l, (a i).X l) → (∀ l, (a' i).X l) → ℚ} {z : EuclideanPlane}

private theorem forallCongrImpCongrRightEq {x₁ x₂ : ∀ o, (detEqFromCols a).X o} (h : ∀ o, (detEqFromCols a).d o = z → x₁ o = x₂ o) :
    PropextCondition_2 a i z x₁ = PropextCondition_2 a i z x₂ ∧ PropextCondition a i z x₁ = PropextCondition a i z x₂ ∧
      PropextCondition_3 a i z x₁ = PropextCondition_3 a i z x₂ := by
  have e : ∀ l, (a i).d l = z → x₁ (some ⟨i, l⟩) = x₂ (some ⟨i, l⟩) := fun l => h (some ⟨i, l⟩)
  have e0 : z = 0 → x₁ none = x₂ none := fun hz => h none hz.symm
  refine ⟨?_, funext fun y => ?_, ?_⟩ <;> simp +contextual only [PropextCondition_2, PropextCondition, PropextCondition_3, e, e0]

private theorem propextInProof : ProdCoeSortCondition (detEqFromCols a).d (detEqFromCols a').d z (aevalIdentityPropextCondition a a' i B z) := by
  intro x₁ x₂ x₁' x₂' h h'
  obtain ⟨-, e₁, e₂⟩ := forallCongrImpCongrRightEq (i := i) h
  obtain ⟨s, e₁', -⟩ := forallCongrImpCongrRightEq (i := i) h'
  unfold aevalIdentityPropextCondition
  rw [e₁, e₂, s, e₁']

private theorem supIdentityIdentity_18 {j : ι} (hj : i ≠ j) (hz : z = 0 ∨ ∃ l, (a' i).d l = z)
    (x) (y') :
    aevalIdentityPropextCondition a a' i B z x (supIdentity a' j y') = aevalIdentity_3 (PropextCondition_3 a i z x) := by
  have hs : ¬PropextCondition_2 a' i z (supIdentity a' j y') := fun ⟨h0, h1⟩ =>
    hz.elim (fun hz => hj (h0 hz).symm) fun ⟨l, hl⟩ => h1 l hl (supIdentityEqNone y' hj l)
  rw [aevalIdentityPropextCondition, aevalIdentityEqZero_3 hs, aevalIdentityEqOne hs, zero_mul, zero_add, one_mul]

private theorem supIdentityIdentity_23 (x) (y' : ∀ l, (a' i).X l) :
    aevalIdentityPropextCondition a a' i B z x (supIdentity a' i y') =
    comapEqValuation B fun p => PropextCondition a i z x p.1 ∧ PropextCondition a' i z (supIdentity a' i y') p.2 := by
  have hs : PropextCondition_2 a' i z (supIdentity a' i y') :=
    ⟨fun _ => rfl, fun l _ => (supIdentityIdentity_4 y' l).trans_ne (Option.some_ne_none _)⟩
  rw [aevalIdentityPropextCondition, aevalIdentityEqOne hs, aevalIdentityEqZero_3 (not_not.2 hs), one_mul, zero_mul, add_zero]

private theorem supIdentityIdentity_22 (hB : ProdCoeSortCondition (a i).d (a' i).d z B) (y) (y') :
    aevalIdentityPropextCondition a a' i B z (supIdentity a i y) (supIdentity a' i y') = B y y' := by
  have h : ∃ p : _ × _, PropextCondition a i z (supIdentity a i y) p.1 ∧ PropextCondition a' i z (supIdentity a' i y') p.2 :=
    ⟨(y, y'), fun l _ => supIdentityIdentity_4 y l, fun l _ => supIdentityIdentity_4 y' l⟩
  rw [supIdentityIdentity_23, comapEqValuation, dif_pos h]
  exact hB _ _ _ _
    (fun l hl => Option.some_injective _ ((h.choose_spec.1 l hl).symm.trans (supIdentityIdentity_4 y l)))
    fun l hl => Option.some_injective _ ((h.choose_spec.2 l hl).symm.trans (supIdentityIdentity_4 y' l))

private theorem existsDiteEqRightFactor {x} {y'} (h : aevalIdentityPropextCondition a a' i B z x (supIdentity a' i y') ≠ 0) {l}
    (hl : (a i).d l = z) : ∃ c, x (some ⟨i, l⟩) = some c := by
  rw [supIdentityIdentity_23, comapEqValuation] at h
  split_ifs at h with hp
  · exact ⟨_, hp.choose_spec.1 l hl⟩
  · exact absurd rfl h
end factor

theorem inlImpRight {a a' : ι → mvPolynomialMatrix A} (h : ∀ i, (a i).CramerGeneratesSolutionsGlobalData (a' i)) : (detEqFromCols a).CramerGeneratesSolutionsGlobalData (detEqFromCols a') := by
  rintro (_ | ⟨i, l⟩)
  · exact Or.inl rfl
  · exact (h i l).imp id fun ⟨l', h'⟩ => ⟨some ⟨i, l'⟩, h'⟩

theorem locInProof_46 {a a' : ι → mvPolynomialMatrix A} (ho : ∀ i, (a i).CramerGeneratesSolutionsGlobalData (a' i)) (h : ∀ i, (a i).Loc (a' i)) :
    (detEqFromCols a).Loc (detEqFromCols a') := by
  classical
  choose K hK hT hw using h
  let Z i := insert 0 (univ.image (a' i).d)
  have hZImpl : ∀ i l, (a i).d l ∈ Z i := fun i l =>
    mem_insert.2 ((ho i l).imp id fun ⟨l', h⟩ => mem_image.2 ⟨l', mem_univ _, h⟩)
  choose B hB depInProof_135 using fun i => prodIdentity_27 (hK i) (Z i) (mem_insert_self 0 _) (hZImpl i)
    fun l => mem_insert_of_mem (mem_image_of_mem _ (mem_univ l))
  let L (x : ∀ o, (detEqFromCols a).X o) (x' : ∀ o, (detEqFromCols a').X o) :=
    aevalIdentity_3 (x none = x' none) * ∏ i, ∏ z ∈ Z i, aevalIdentityPropextCondition a a' i (B i z) z x x'
  have hE : ∀ i y y', L (supIdentity a i y) (supIdentity a' i y') = K i y y' := fun i y y' => by
    have h0 : supIdentity a i y none = supIdentity a' i y' none := rfl
    dsimp only [L]
    rw [depInProof_135, aevalIdentityEqOne h0, one_mul,
      prod_eq_single i (fun j _ hj => prod_eq_one fun z hz => ?_) (by simp)]
    · exact prod_congr rfl fun z _ => supIdentityIdentity_22 (hB i z) y y'
    · rw [supIdentityIdentity_18 hj
          ((mem_insert.1 hz).imp id fun h => (mem_image.1 h).imp fun _ h => h.2),
        aevalIdentityEqOne (show PropextCondition_3 a j z (supIdentity a i y) from fun l _ => supIdentityEqNone y hj l)]
  have hL : ∀ i x y', L x (supIdentity a' i y') ≠ 0 → ∃ y, x = supIdentity a i y := fun i x y' hx => by
    simp only [L, mul_ne_zero_iff, prod_ne_zero_iff, aevalIdentityIffP] at hx
    choose y hy using fun l => existsDiteEqRightFactor (hx.2 i (mem_univ i) _ (hZImpl i l)) rfl
    refine ⟨y, (iffSupIdentity y).2 ⟨hx.1, fun j l hj => ?_, hy⟩⟩
    have := hx.2 j (mem_univ j) _ (hZImpl j l)
    rw [supIdentityIdentity_18 hj (ho j l)] at this
    exact aevalIdentityIffP.1 this l rfl
  refine Loc.locInProof_5 (P := fun ω => ∀ l, (a' ω.1).X l) (fun ω => supIdentity a' ω.1)
    (fun ω => (a' ω.1).T ω.2) (supIdentityIdentity_2 a') (K := L)
    (mulMemSubmonoid (ProdCoeSortCondition.zModIff (z := 0) ?_) (prodMemSubmonoid _ fun i _ => prodMemSubmonoid _ fun z _ =>
      (propextInProof (B := B i z)).zModIff)) ?_ ?_
  · intro x₁ x₂ x₁' x₂' h h'
    dsimp only
    rw [h none rfl, h' none rfl]
  · rintro ⟨i, ω⟩ x
    by_cases hx : ∃ y, x = supIdentity a i y
    · obtain ⟨y, rfl⟩ := hx
      rw [supIdentityIdentity_10, hT i ω y]
      exact sum_congr rfl fun y' _ => by rw [hE]
    · rw [show (detEqFromCols a).T (i, ω) x = 0 from by_contra fun h0 => hx (strictMonoEqValuation h0)]
      exact (sum_eq_zero fun y' _ => by rw [not_not.1 (mt (hL i x y') hx), zero_mul]).symm
  · rintro ⟨i, ω⟩ x y' hc hx
    obtain ⟨y, rfl⟩ := hL i x y' hx
    exact (supIdentityIdentity_3 y).trans_le ((hw i ω y y' hc ((hE i y y').symm ▸ hx)).trans (supIdentityIdentity_3 y').ge)

theorem relationReflTransGen {a a' : ι → mvPolynomialMatrix A} (h : ∀ i, (a i).ZXCondition (a' i)) : (detEqFromCols a).ZXCondition (detEqFromCols a') := by
  exact (relationGt_2 (fun _ => MatrixTranslateIsSymmPhaseCases.reflImpl) h).lift detEqFromCols fun _ _ hs => locIff.2
    ⟨inlImpRight fun i => (locIff.1 (hs i)).1,
      locInProof_46 (fun i => (locIff.1 (hs i)).1) fun i => (locIff.1 (hs i)).2⟩

end ArithmeticProofFramework.FlatRealization.mvPolynomialMatrix
