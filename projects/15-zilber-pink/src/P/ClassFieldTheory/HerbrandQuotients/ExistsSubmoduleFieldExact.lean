import Mathlib
import P.ClassFieldTheory.HerbrandQuotients.SubmoduleFieldCondition
import P.ClassFieldTheory.HerbrandQuotients.RangeLeKer

namespace DeductionImpl

namespace ArtinReciprocity

namespace AddMonoidEndTheory

variable {A : Type*} [AddCommGroup A]

private structure RealDepData (X Y Z : Type*) [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z] where
  f : X →+ Y
  g : Y →+ Z
  hf : Function.Injective f
  hg : Function.Surjective g
  hfg : Function.Exact f g
  InrGtCondition : X →+ X
  FixMemMvPolynomialSymplecticGroup : X →+ X
  PB : Y →+ Y
  valuationSubringOver : Y →+ Y
  submoduleInProof_14 : Z →+ Z
  IntermediateFieldCondition_2 : Z →+ Z
  mvPolynomialPowerSeries : ∀ a, f (InrGtCondition a) = PB (f a)
  mvPolynomialEval_2 : ∀ a, f (FixMemMvPolynomialSymplecticGroup a) = valuationSubringOver (f a)
  constInProof_2 : ∀ b, g (PB b) = submoduleInProof_14 (g b)
  matrixGeneralLinearGroup_3 : ∀ b, g (valuationSubringOver b) = IntermediateFieldCondition_2 (g b)
  hValueEqZero_13 : ∀ b, PB (valuationSubringOver b) = 0
  hValueEqZero_14 : ∀ b, valuationSubringOver (PB b) = 0

namespace RealDepData

private def swap {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (K : RealDepData X Y Z) : RealDepData X Y Z where
  f := K.f
  g := K.g
  hf := K.hf
  hg := K.hg
  hfg := K.hfg
  InrGtCondition := K.FixMemMvPolynomialSymplecticGroup
  FixMemMvPolynomialSymplecticGroup := K.InrGtCondition
  PB := K.valuationSubringOver
  valuationSubringOver := K.PB
  submoduleInProof_14 := K.IntermediateFieldCondition_2
  IntermediateFieldCondition_2 := K.submoduleInProof_14
  mvPolynomialPowerSeries := K.mvPolynomialEval_2
  mvPolynomialEval_2 := K.mvPolynomialPowerSeries
  constInProof_2 := K.matrixGeneralLinearGroup_3
  matrixGeneralLinearGroup_3 := K.constInProof_2
  hValueEqZero_13 := K.hValueEqZero_14
  hValueEqZero_14 := K.hValueEqZero_13

private def kerInProof_3 {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (K : RealDepData X Y Z) : K.InrGtCondition.ker →+ K.PB.ker :=
  AddMonoidHom.mk' (fun x => ⟨K.f (x : X), by
    rw [AddMonoidHom.mem_ker, ← K.mvPolynomialPowerSeries, AddMonoidHom.mem_ker.mp x.2, map_zero]⟩)
    (fun x y => Subtype.ext (map_add K.f (x : X) y))

private def kerSubmodule {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (K : RealDepData X Y Z) : K.PB.ker →+ K.submoduleInProof_14.ker :=
  AddMonoidHom.mk' (fun x => ⟨K.g (x : Y), by
    rw [AddMonoidHom.mem_ker, ← K.constInProof_2, AddMonoidHom.mem_ker.mp x.2, map_zero]⟩)
    (fun x y => Subtype.ext (map_add K.g (x : Y) y))

private def kerRange {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (K : RealDepData X Y Z) :
    (K.InrGtCondition.ker ⧸ K.FixMemMvPolynomialSymplecticGroup.range.addSubgroupOf K.InrGtCondition.ker) →+
      (K.PB.ker ⧸ K.valuationSubringOver.range.addSubgroupOf K.PB.ker) :=
  QuotientAddGroup.map _ _ K.kerInProof_3 (by
    intro x hx
    rw [AddSubgroup.mem_comap, AddSubgroup.mem_addSubgroupOf]
    rw [AddSubgroup.mem_addSubgroupOf] at hx
    obtain ⟨a, ha⟩ := hx
    exact ⟨K.f a, by rw [← K.mvPolynomialEval_2, ha]; rfl⟩)

private def kerRange_2 {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (K : RealDepData X Y Z) :
    (K.PB.ker ⧸ K.valuationSubringOver.range.addSubgroupOf K.PB.ker) →+
      (K.submoduleInProof_14.ker ⧸ K.IntermediateFieldCondition_2.range.addSubgroupOf K.submoduleInProof_14.ker) :=
  QuotientAddGroup.map _ _ K.kerSubmodule (by
    intro x hx
    rw [AddSubgroup.mem_comap, AddSubgroup.mem_addSubgroupOf]
    rw [AddSubgroup.mem_addSubgroupOf] at hx
    obtain ⟨a, ha⟩ := hx
    exact ⟨K.g a, by rw [← K.matrixGeneralLinearGroup_3, ha]; rfl⟩)

private theorem exists_liftImpl {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (K : RealDepData X Y Z) (c : K.submoduleInProof_14.ker) :
    ∃ p : X × Y, K.g p.2 = c ∧ K.f p.1 = K.PB p.2 := by
  obtain ⟨b, hb⟩ := K.hg c
  have h0 : K.g (K.PB b) = 0 := by rw [K.constInProof_2, hb, AddMonoidHom.mem_ker.mp c.2]
  obtain ⟨a, ha⟩ := (K.hfg (K.PB b)).mp h0
  exact ⟨(a, b), hb, ha⟩

private theorem aMemKer_2 {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (K : RealDepData X Y Z) (a : X) (b : Y) (h : K.f a = K.PB b) :
    a ∈ K.FixMemMvPolynomialSymplecticGroup.ker := by
  rw [AddMonoidHom.mem_ker]
  apply K.hf
  rw [K.mvPolynomialEval_2, h, K.hValueEqZero_14, map_zero]

private theorem subMemRange {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (K : RealDepData X Y Z) (a a' : X) (b b' : Y) (hb : K.g b = K.g b')
    (ha : K.f a = K.PB b) (ha' : K.f a' = K.PB b') : a - a' ∈ K.InrGtCondition.range := by
  have h0 : K.g (b - b') = 0 := by rw [map_sub, hb, sub_self]
  obtain ⟨x, hx⟩ := (K.hfg (b - b')).mp h0
  refine ⟨x, K.hf ?_⟩
  rw [K.mvPolynomialPowerSeries, hx, map_sub, map_sub, ha, ha']

private noncomputable def kerRange_3 {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (K : RealDepData X Y Z) (c : K.submoduleInProof_14.ker) :
    K.FixMemMvPolynomialSymplecticGroup.ker ⧸ K.InrGtCondition.range.addSubgroupOf K.FixMemMvPolynomialSymplecticGroup.ker :=
  QuotientAddGroup.mk ⟨(Classical.choose (K.exists_liftImpl c)).1,
    K.aMemKer_2 _ _ (Classical.choose_spec (K.exists_liftImpl c)).2⟩

private theorem kerRangeEqQuotientAddGroup {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (K : RealDepData X Y Z) (c : K.submoduleInProof_14.ker) (a : X) (b : Y) (hb : K.g b = c)
    (ha : K.f a = K.PB b) :
    K.kerRange_3 c = QuotientAddGroup.mk ⟨a, K.aMemKer_2 a b ha⟩ := by
  have hs := Classical.choose_spec (K.exists_liftImpl c)
  unfold kerRange_3
  rw [QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf]
  have := K.subMemRange a _ b _ (hb.trans hs.1.symm) ha hs.2
  have e : (↑(-(⟨(Classical.choose (K.exists_liftImpl c)).1,
      K.aMemKer_2 _ _ hs.2⟩ : K.FixMemMvPolynomialSymplecticGroup.ker) + ⟨a, K.aMemKer_2 a b ha⟩) : X) =
      a - (Classical.choose (K.exists_liftImpl c)).1 := by
    simp only [AddSubgroup.coe_add, AddSubgroup.coe_neg]
    abel
  rw [e]
  exact this

private noncomputable def submoduleKer {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (K : RealDepData X Y Z) :
    K.submoduleInProof_14.ker →+ (K.FixMemMvPolynomialSymplecticGroup.ker ⧸ K.InrGtCondition.range.addSubgroupOf K.FixMemMvPolynomialSymplecticGroup.ker) :=
  AddMonoidHom.mk' K.kerRange_3 (fun c c' => by
    have h1 := Classical.choose_spec (K.exists_liftImpl c)
    have h2 := Classical.choose_spec (K.exists_liftImpl c')
    rw [K.kerRangeEqQuotientAddGroup (c + c') ((Classical.choose (K.exists_liftImpl c)).1 +
      (Classical.choose (K.exists_liftImpl c')).1)
      ((Classical.choose (K.exists_liftImpl c)).2 + (Classical.choose (K.exists_liftImpl c')).2)
      (by rw [map_add, h1.1, h2.1]; rfl) (by rw [map_add, map_add, h1.2, h2.2])]
    rfl)

private theorem submoduleKerEqKerRange {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (K : RealDepData X Y Z) (c : K.submoduleInProof_14.ker) : K.submoduleKer c = K.kerRange_3 c := rfl

private noncomputable def delta {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (K : RealDepData X Y Z) :
    (K.submoduleInProof_14.ker ⧸ K.IntermediateFieldCondition_2.range.addSubgroupOf K.submoduleInProof_14.ker) →+
      (K.FixMemMvPolynomialSymplecticGroup.ker ⧸ K.InrGtCondition.range.addSubgroupOf K.FixMemMvPolynomialSymplecticGroup.ker) :=
  QuotientAddGroup.lift _ K.submoduleKer (by
    intro c hc
    rw [AddSubgroup.mem_addSubgroupOf] at hc
    obtain ⟨c', hc'⟩ := hc
    obtain ⟨b', hb'⟩ := K.hg c'
    rw [AddMonoidHom.mem_ker, submoduleKerEqKerRange,
      K.kerRangeEqQuotientAddGroup c 0 (K.valuationSubringOver b') (by rw [K.matrixGeneralLinearGroup_3, hb', hc']) (by rw [map_zero, K.hValueEqZero_13])]
    rfl)


private theorem kerRangeEqQuotientAddGroup_3 {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (K : RealDepData X Y Z) (x : K.InrGtCondition.ker) :
    K.kerRange (QuotientAddGroup.mk x) = QuotientAddGroup.mk (K.kerInProof_3 x) := rfl

private theorem kerRangeEqQuotientAddGroup_2 {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (K : RealDepData X Y Z) (x : K.PB.ker) :
    K.kerRange_2 (QuotientAddGroup.mk x) = QuotientAddGroup.mk (K.kerSubmodule x) := rfl

private theorem deltaEqKerRange {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (K : RealDepData X Y Z) (c : K.submoduleInProof_14.ker) :
    K.delta (QuotientAddGroup.mk c) = K.kerRange_3 c := rfl

private theorem exactKerRange {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (K : RealDepData X Y Z) : Function.Exact K.kerRange K.kerRange_2 := by
  intro y
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective y
  constructor
  · intro h
    rw [kerRangeEqQuotientAddGroup_2, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf] at h
    obtain ⟨c', hc'⟩ := h
    have hc2Impl : K.IntermediateFieldCondition_2 c' = K.g (x : Y) := hc'
    obtain ⟨b', hb'⟩ := K.hg c'
    have h0 : K.g ((x : Y) - K.valuationSubringOver b') = 0 := by rw [map_sub, K.matrixGeneralLinearGroup_3, hb', hc2Impl, sub_self]
    obtain ⟨a, ha⟩ := (K.hfg _).mp h0
    have hPa : K.InrGtCondition a = 0 := K.hf (by
      rw [K.mvPolynomialPowerSeries, ha, map_sub, K.hValueEqZero_13, AddMonoidHom.mem_ker.mp x.2, sub_zero, map_zero])
    refine ⟨QuotientAddGroup.mk ⟨a, hPa⟩, ?_⟩
    rw [kerRangeEqQuotientAddGroup_3, QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf]
    refine ⟨b', ?_⟩
    show K.valuationSubringOver b' = -(K.f a) + (x : Y)
    rw [ha]
    abel
  · rintro ⟨z, hz⟩
    rw [← hz]
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective z
    rw [kerRangeEqQuotientAddGroup_3, kerRangeEqQuotientAddGroup_2, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
    refine ⟨0, ?_⟩
    show K.IntermediateFieldCondition_2 0 = K.g (K.f (a : X))
    rw [map_zero, (K.hfg (K.f (a : X))).mpr ⟨a, rfl⟩]

private theorem exactKerRange_2 {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (K : RealDepData X Y Z) : Function.Exact K.kerRange_2 K.delta := by
  intro y
  obtain ⟨c, rfl⟩ := QuotientAddGroup.mk_surjective y
  have hs := Classical.choose_spec (K.exists_liftImpl c)
  constructor
  · intro h
    rw [deltaEqKerRange, K.kerRangeEqQuotientAddGroup c _ _ hs.1 hs.2, QuotientAddGroup.eq_zero_iff,
      AddSubgroup.mem_addSubgroupOf] at h
    obtain ⟨a'', ha''⟩ := h
    have ha2Impl : K.InrGtCondition a'' = (Classical.choose (K.exists_liftImpl c)).1 := ha''
    have hkerImpl : (Classical.choose (K.exists_liftImpl c)).2 - K.f a'' ∈ K.PB.ker := by
      rw [AddMonoidHom.mem_ker, map_sub, ← K.mvPolynomialPowerSeries, ha2Impl, hs.2, sub_self]
    refine ⟨QuotientAddGroup.mk ⟨_, hkerImpl⟩, ?_⟩
    rw [kerRangeEqQuotientAddGroup_2]
    congr 1
    apply Subtype.ext
    show K.g ((Classical.choose (K.exists_liftImpl c)).2 - K.f a'') = c
    rw [map_sub, hs.1, (K.hfg _).mpr ⟨a'', rfl⟩, sub_zero]
  · rintro ⟨z, hz⟩
    rw [← hz]
    obtain ⟨b, rfl⟩ := QuotientAddGroup.mk_surjective z
    rw [kerRangeEqQuotientAddGroup_2, deltaEqKerRange,
      K.kerRangeEqQuotientAddGroup _ 0 (b : Y) rfl (by rw [map_zero, AddMonoidHom.mem_ker.mp b.2])]
    rfl

private theorem exactDelta {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (K : RealDepData X Y Z) : Function.Exact K.delta K.swap.kerRange := by
  intro y
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
  constructor
  · intro h
    have h2 := (kerRangeEqQuotientAddGroup_3 K.swap a).symm.trans h
    rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf] at h2
    obtain ⟨b, hb⟩ := h2
    have hb' : K.f (a : X) = K.PB b := hb.symm
    have hc : K.g b ∈ K.submoduleInProof_14.ker := by
      rw [AddMonoidHom.mem_ker, ← K.constInProof_2, ← hb', (K.hfg _).mpr ⟨_, rfl⟩]
    refine ⟨QuotientAddGroup.mk ⟨K.g b, hc⟩, ?_⟩
    rw [deltaEqKerRange, K.kerRangeEqQuotientAddGroup _ (a : X) b rfl hb']
  · rintro ⟨z, hz⟩
    rw [← hz]
    obtain ⟨c, rfl⟩ := QuotientAddGroup.mk_surjective z
    have hs := Classical.choose_spec (K.exists_liftImpl c)
    rw [deltaEqKerRange, K.kerRangeEqQuotientAddGroup c _ _ hs.1 hs.2]
    refine (kerRangeEqQuotientAddGroup_3 K.swap ⟨(Classical.choose (K.exists_liftImpl c)).1,
      K.aMemKer_2 _ _ hs.2⟩).trans ?_
    rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
    exact ⟨(Classical.choose (K.exists_liftImpl c)).2, hs.2.symm⟩

end RealDepData

theorem existsSubmoduleFieldExact {B C : Type*} [AddCommGroup B] [AddCommGroup C]
    (σA : AddMonoid.End A) (addMonoidEndInProof_9 : AddMonoid.End B) (addMonoidEndInProof_11 : AddMonoid.End C) (n : ℕ)
    (f : A →+ B) (g : B →+ C) (hf : Function.Injective f) (hg : Function.Surjective g)
    (hfg : Function.Exact f g) (hfσ : ∀ a, f (σA a) = addMonoidEndInProof_9 (f a)) (finiteIndexInProof_21 : ∀ b, g (addMonoidEndInProof_9 b) = addMonoidEndInProof_11 (g b))
    (hA : σA ^ n = 1) (hB : addMonoidEndInProof_9 ^ n = 1) (hC : addMonoidEndInProof_11 ^ n = 1) :
    ∃ (f₀ : submoduleField σA n →+ submoduleField addMonoidEndInProof_9 n) (f₁ : submoduleField addMonoidEndInProof_9 n →+ submoduleField addMonoidEndInProof_11 n) (f₂ : submoduleField addMonoidEndInProof_11 n →+ KerRangeCarrier σA n)
      (f₃ : KerRangeCarrier σA n →+ KerRangeCarrier addMonoidEndInProof_9 n) (f₄ : KerRangeCarrier addMonoidEndInProof_9 n →+ KerRangeCarrier addMonoidEndInProof_11 n) (f₅ : KerRangeCarrier addMonoidEndInProof_11 n →+ submoduleField σA n),
      Function.Exact f₀ f₁ ∧ Function.Exact f₁ f₂ ∧ Function.Exact f₂ f₃ ∧
      Function.Exact f₃ f₄ ∧ Function.Exact f₄ f₅ ∧ Function.Exact f₅ f₀ := by
  have hpf : ∀ (i : ℕ) (a : A), f ((σA ^ i) a) = (addMonoidEndInProof_9 ^ i) (f a) := by
    intro i
    induction i with
    | zero => intro a; rfl
    | succ i ih =>
      intro a
      rw [pow_succ', pow_succ']
      exact (hfσ _).trans (congrArg addMonoidEndInProof_9 (ih a))
  have hpg : ∀ (i : ℕ) (b : B), g ((addMonoidEndInProof_9 ^ i) b) = (addMonoidEndInProof_11 ^ i) (g b) := by
    intro i
    induction i with
    | zero => intro b; rfl
    | succ i ih =>
      intro b
      rw [pow_succ', pow_succ']
      exact (finiteIndexInProof_21 _).trans (congrArg addMonoidEndInProof_11 (ih b))
  have hsfImpl : ∀ (m : ℕ) (x : _), f ((∑ i ∈ Finset.range m, σA ^ i) x) =
      (∑ i ∈ Finset.range m, addMonoidEndInProof_9 ^ i) (f x) := by
    intro m
    induction m with
    | zero =>
      intro x
      rw [Finset.sum_range_zero, Finset.sum_range_zero]
      exact map_zero f
    | succ m ih =>
      intro x
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      show f ((∑ i ∈ Finset.range m, σA ^ i) x + (σA ^ m) x) =
        (∑ i ∈ Finset.range m, addMonoidEndInProof_9 ^ i) (f x) + (addMonoidEndInProof_9 ^ m) (f x)
      rw [map_add, ih, hpf]
  have hsg : ∀ (m : ℕ) (x : _), g ((∑ i ∈ Finset.range m, addMonoidEndInProof_9 ^ i) x) =
      (∑ i ∈ Finset.range m, addMonoidEndInProof_11 ^ i) (g x) := by
    intro m
    induction m with
    | zero =>
      intro x
      rw [Finset.sum_range_zero, Finset.sum_range_zero]
      exact map_zero g
    | succ m ih =>
      intro x
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      show g ((∑ i ∈ Finset.range m, addMonoidEndInProof_9 ^ i) x + (addMonoidEndInProof_9 ^ m) x) =
        (∑ i ∈ Finset.range m, addMonoidEndInProof_11 ^ i) (g x) + (addMonoidEndInProof_11 ^ m) (g x)
      rw [map_add, ih, hpg]
  let K : RealDepData A B C :=
    { f := f, g := g, hf := hf, hg := hg, hfg := hfg
      InrGtCondition := ((1 - σA : AddMonoid.End A) : A →+ A)
      FixMemMvPolynomialSymplecticGroup := (addMonoidEndInProof σA n : A →+ A)
      PB := ((1 - addMonoidEndInProof_9 : AddMonoid.End B) : B →+ B)
      valuationSubringOver := (addMonoidEndInProof addMonoidEndInProof_9 n : B →+ B)
      submoduleInProof_14 := ((1 - addMonoidEndInProof_11 : AddMonoid.End C) : C →+ C)
      IntermediateFieldCondition_2 := (addMonoidEndInProof addMonoidEndInProof_11 n : C →+ C)
      mvPolynomialPowerSeries := fun a => by
        show f (a - σA a) = f a - addMonoidEndInProof_9 (f a)
        rw [map_sub, hfσ]
      mvPolynomialEval_2 := fun a => hsfImpl n a
      constInProof_2 := fun b => by
        show g (b - addMonoidEndInProof_9 b) = g b - addMonoidEndInProof_11 (g b)
        rw [map_sub, finiteIndexInProof_21]
      matrixGeneralLinearGroup_3 := fun b => hsg n b
      hValueEqZero_13 := fun b => rangeLeKer addMonoidEndInProof_9 n hB ⟨b, rfl⟩
      hValueEqZero_14 := fun b => rangeLeKer_2 addMonoidEndInProof_9 n hB ⟨b, rfl⟩ }
  exact ⟨K.kerRange, K.kerRange_2, K.delta, K.swap.kerRange, K.swap.kerRange_2, K.swap.delta, K.exactKerRange,
    K.exactKerRange_2, K.exactDelta, K.swap.exactKerRange, K.swap.exactKerRange_2, K.swap.exactDelta⟩

end AddMonoidEndTheory

end ArtinReciprocity

end DeductionImpl
