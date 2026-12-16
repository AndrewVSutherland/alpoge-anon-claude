module
public import P.GaloisGaussianGeometry.RelativeSizeBounds.FoundationsLemmas3
public import P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.RelBound

@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace ArithmeticProofFramework.ZeroNeTopSupMemTheory
open SubmoduleSystem SubmoduleSystem.Sub ClosedSubmoduleSystem
variable {T : ClosedSubmoduleSystem} {ι κ : Type} [Fintype ι] [Fintype κ] {S S' X Y : T.toSubmoduleSystem.Sub ι}
    {n : T.toSubmoduleSystem.Sub Unit}

theorem comapDistinctEqZero (X : T.toSubmoduleSystem.Sub ι) : T.comapDistinct X X = 0 := sub_self _

theorem comapDistinctEqRel_2 (h : X ≤ Y) : T.comapDistinct X Y = -(T.rel Y X).toReal := by
  simp [ClosedSubmoduleSystem.comapDistinct, T.rel_eq_zero_of_le h]

theorem comapDistinctEqRel (h : Y ≤ X) : T.comapDistinct X Y = (T.rel X Y).toReal := by
  simp [ClosedSubmoduleSystem.comapDistinct, T.rel_eq_zero_of_le h]

theorem comapDistinctBound_2 (h : X ≤ Y) (hX : T.rel S X ≠ ∞) (hY : T.rel Y S ≠ ∞) : T.comapDistinct X S ≤ T.comapDistinct Y S := by
  rw [ClosedSubmoduleSystem.comapDistinct, ClosedSubmoduleSystem.comapDistinct]
  linarith [ENNReal.toReal_mono hY (T.relBound_3 h S),
    ENNReal.toReal_mono hX (T.relBound S h)]

theorem relDistinct_10 {Z : T.toSubmoduleSystem.Sub ι} (h : T.rel X Y ≠ ∞) (h' : T.rel Y Z ≠ ∞) : T.rel X Z ≠
    ∞ := ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨h, h'⟩) (T.relBound_2 X Y Z)

theorem relDistinct (hX : X ∈ T.C ι) (hY : Y ∈ T.L ι) : T.rel X Y ≠ ∞ :=
    relDistinct_10 (relDistinct_3 hX) (T.fin Y hY).2

theorem submoduleSystemSubMem_2 : T.o ∈ T.L Unit := by simpa only [ClosedSubmoduleSystem.nIdentity] using T.pow_mem Unit

theorem valueNonneg_36 (S : T.toSubmoduleSystem.Sub ι) : 0 ≤ T.localRank S := ENNReal.toReal_nonneg

theorem hSLe (hS' : T.IsPure S') (h : S ≤ S') : T.localRank S ≤ T.localRank S' :=
    ENNReal.toReal_mono (relDistinct hS'.1 (hSTendstoMem 1 (T.pow_mem ι))) (T.relBound_3 h _)

theorem inrBoundEqS (hS : T.IsPure S) : T.inrBound S = S :=
    le_antisymm (inrBoundBound_2 hS.1 hS le_rfl) (inrBoundBound hS.1 hS.2.1).2.1

theorem pureSubNonnegEq (hS : T.IsPure S) {r s : ℝ} (h : r ≤ s) : T.scale r S ⊓ T.scale s (T.o.pow ι) =
    T.scale s S := by
  rw [show s = r + (s - r) by ring, singleEqMul _ _ hSSIdentityMem, singleEqMul _ _ hS.1,
    ← hS.2.2 (s - r) (sub_nonneg.2 h), infMemHSEq _ hS.1 (T.scale_mem_C _ _ hSSIdentityMem)]

theorem relEqENNReal_45 (hS : T.IsPure S) (r s : ℝ) :
    T.rel (T.scale r S) (T.scale s S) = ENNReal.ofReal ((s - r) * T.localRank S) := by
  rcases le_total r s with h | h
  · have e := ClosedSubmoduleSystem.relEqENNReal r hS.1 (T.scale_mem_C (s - r) S hS.1)
    rw [← singleEqMul _ _ hS.1, show r + (s - r) = s by ring] at e
    rw [e, hS.relEqENNReal (sub_nonneg.2 h)]
  · rw [T.rel_eq_zero_of_le (subAddCancelSubNonnegLe h hS.1), eq_comm, ENNReal.ofReal_eq_zero]
    nlinarith [valueNonneg_36 S]

theorem relEqENNReal_27 (hS : T.IsPure S) (r : ℝ) : T.rel (T.scale r S) S = ENNReal.ofReal (-r * T.localRank S) :=
    by
  simpa only [sIdentity hS.1, zero_sub] using relEqENNReal_45 hS r 0

theorem relEqENNReal_28 (hS : T.IsPure S) (r : ℝ) : T.rel S (T.scale r S) = ENNReal.ofReal (r * T.localRank S) :=
    by
  simpa only [sIdentity hS.1, sub_zero] using relEqENNReal_45 hS 0 r

theorem comapDistinctEqMul (hS : T.IsPure S) (φ : ℝ) : T.comapDistinct (T.scale (-φ) S) S = φ * T.localRank S := by
  rw [ClosedSubmoduleSystem.comapDistinct, relEqENNReal_27 hS, relEqENNReal_28 hS, neg_neg, neg_mul, ENNReal.toReal_ofReal',
    ENNReal.toReal_ofReal', max_zero_sub_max_neg_zero_eq_self]

theorem addLeS {S'' : T.toSubmoduleSystem.Sub ι} (hS : T.IsPure S) (hS' : T.IsPure S') (hS'' : T.IsPure S'')
    (h : S ⊔ S' ≤ S'') :
    T.localRank S + T.localRank S' ≤ T.localRank S'' + T.localRank (S ⊓ S') := by
  have e := inrBoundIdentity_3 hS.1 hS.2.1 hS'.1 hS'.2.1
  rw [inrBoundEqS hS, inrBoundEqS hS', inrBoundEqS (hS.degreeOfLeN hS')] at e
  linarith [hSLe hS'' (inrBoundBound_2 ((T.C ι).sup_mem hS.1 hS'.1) hS'' h)]

theorem comapSubmoduleBound_3 (t : Matrix κ ι ℤ) {B : T.toSubmoduleSystem.Sub κ} (hS : T.IsPure S)
    (hK : T.IsPure (S ⊓ Sub.comap t ⊥))
    (hB : T.IsPure B) (h : S.map t ≤ B) : T.localRank S ≤ T.localRank (S ⊓ Sub.comap t ⊥) + T.localRank B := by
  have e := inrBoundIdentity_2 t hS.1 hS.2.1
  rw [inrBoundEqS hS, inrBoundEqS hK] at e
  linarith [hSLe hB (inrBoundBound_2 (T.map_mem_C t S hS.1) hB h)]

theorem relDistinct_14 (hS : T.IsPure S) (hn : n ∈ T.L Unit) (φ : ℝ) : T.rel (T.scale φ S) (n.pow ι) ≠
    ∞ := relDistinct (T.scale_mem_C φ S hS.1) (ClosedSubmoduleSystem.subUnivIdentityMem hn)

theorem relDistinct_19 (hS : T.IsPure S) (hn : n ∈ T.L Unit) (φ : ℝ) :
    T.rel (T.scale φ S) (n.pow ι ⊓ T.scale φ S) ≠ ∞ := by
  rw [inf_comm, T.rel_inf]
  exact relDistinct_14 hS hn φ

theorem relDistinct_8 (hS : T.IsPure S) {φ : ℝ} (h : X ≤ T.scale φ S) : T.rel X S ≠ ∞ :=
    ne_top_of_le_ne_top (by simp [relEqENNReal_27 hS]) (T.relBound_3 h S)

theorem relDistinct_9 (hS : T.IsPure S) (hn : n ∈ T.L Unit) (φ : ℝ) :
    T.rel S (n.pow ι ⊓ T.scale φ S) ≠ ∞ :=
    relDistinct_10 (by simp [relEqENNReal_28 hS]) (relDistinct_19 hS hn φ)

theorem comapDistinctEqRel_3 (hS : T.IsPure S) (hn : n ∈ T.L Unit) (φ : ℝ) : T.comapDistinct (n.pow ι ⊓ T.scale (-φ) S) S =
    φ * T.localRank S - (T.rel (T.scale (-φ) S) (n.pow ι)).toReal := by
  have hQP : n.pow ι ⊓ T.scale (-φ) S ≤ T.scale (-φ) S := inf_le_right
  rw [comapDistinctIdentity_2 ((T.rel_eq_zero_of_le hQP).trans_ne ENNReal.zero_ne_top) (relDistinct_19 hS hn _)
      (relDistinct_8 hS le_rfl) ((relEqENNReal_28 hS _).trans_ne ENNReal.ofReal_ne_top),
    comapDistinctEqRel_2 hQP, comapDistinctEqMul hS, inf_comm, T.rel_inf]
  ring

theorem comapDistinctLeRel (hS : T.IsPure S) (hn : n ∈ T.L Unit) {φ : ℝ} (h : 0 ≤ φ) :
    T.comapDistinct (n.pow ι ⊓ T.scale (-φ) S) S ≤ (T.rel (n.pow ι) (T.o.pow ι)).toReal := by
  have hP : T.scale (-φ) S ⊓ T.o.pow ι = S := by
    simpa only [sIdentity hSSIdentityMem, sIdentity hS.1] using pureSubNonnegEq hS (neg_nonpos.2 h)
  have e : T.rel (n.pow ι ⊓ T.scale (-φ) S) S = T.rel (n.pow ι ⊓ T.scale (-φ) S) (T.o.pow ι) :=
    T.relIdentity_3 (by rw [inf_assoc, inf_assoc, hP, inf_eq_right.2 (hP.symm.le.trans inf_le_left)])
  rw [ClosedSubmoduleSystem.comapDistinct, e]
  exact (sub_le_self _ ENNReal.toReal_nonneg).trans
    (ENNReal.toReal_mono (T.fin _ (ClosedSubmoduleSystem.subUnivIdentityMem hn)).1 (T.relBound_3 inf_le_left _))

theorem iocIdentity (hS : T.IsPure S) {φ ψ : ℝ} (h : n ≤ T.scale (-φ) T.o) (hψ : φ ≤ ψ) :
    n.pow ι ⊓ T.scale (-ψ) S = n.pow ι ⊓ T.scale (-φ) S := by
  have hn' : n.pow ι ≤ T.scale (-φ) (T.o.pow ι) :=
    (SubmoduleSystem.Sub.relLe h).trans_eq (univIdentitySupIdentityEq _ (T.L_le_C Unit submoduleSystemSubMem_2)).symm
  rw [← pureSubNonnegEq hS (neg_le_neg hψ), inf_comm (T.scale (-ψ) S), ← inf_assoc, inf_eq_left.2 hn']

theorem valueNonneg_80 {φ : ℝ} (h : T.scale φ T.o ≤ T.scale (-φ) T.o) : 0 ≤ φ := by
  obtain ⟨ho, hr⟩ := cardIdentity_5 (T := T) (ι := Unit)
  rw [ClosedSubmoduleSystem.nIdentity] at ho hr
  have e := relEqENNReal_45 ho φ (-φ)
  rw [T.rel_eq_zero_of_le h, hr, Fintype.card_unit, Nat.cast_one, mul_one, eq_comm,
    ENNReal.ofReal_eq_zero] at e
  linarith

theorem relLeENNReal_6 (hS : T.IsPure S) (hS' : T.IsPure S') (h : S ≤ S') {φ : ℝ} (hφ : 0 ≤ φ)
    (hn : T.scale φ T.o ≤ n) : T.rel (T.scale (-φ) S') (n.pow ι) ≤
      ENNReal.ofReal (2 * φ * (T.localRank S' - T.localRank S)) + T.rel (T.scale (-φ) S) (n.pow ι) := by
  have hn' : T.scale φ (T.o.pow ι) ≤ n.pow ι :=
    (univIdentitySupIdentityEq _ (T.L_le_C Unit submoduleSystemSubMem_2)).trans_le (SubmoduleSystem.Sub.relLe hn)
  refine (T.relBound_2 _ (T.scale (-φ) S ⊔ n.pow ι) _).trans ?_
  rw [T.relIdentity]
  refine add_le_add_left ((T.relBound _ (sup_le_sup_left hn' _)).trans ?_) _
  rw [T.scale_sup_scale (-φ) φ S hS.1, show φ - -φ = 2 * φ by ring,
    ClosedSubmoduleSystem.relEqENNReal _ hS'.1 (T.L_le_C ι (T.sup_scale_mem_L _ S hS.1))]
  simpa only [inf_eq_right.2 h, ClosedSubmoduleSystem.subInProof] using hS'.relLeENNReal_2 hS (mul_nonneg zero_le_two hφ)

end ArithmeticProofFramework.ZeroNeTopSupMemTheory
