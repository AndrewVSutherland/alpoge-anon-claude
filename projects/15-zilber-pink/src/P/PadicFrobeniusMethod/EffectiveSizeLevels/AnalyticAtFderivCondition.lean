import P.PadicFrobeniusMethod.EffectiveSizeLevels.Sized
import P.PureShimuraBounds.ZariskiClosureBounds.ExplicitInequalities
import P.PadicFrobeniusMethod.ChevalleyCartanDecomposition.DetLeSubgroup
import P.PadicFrobeniusMethod.LocalFrobeniusData.RelativeInequalityAt
import P.SiegelThetaBounds.ThetaNullValues.SubIffHscalarCondition

set_option autoImplicit false
set_option synthInstance.checkSynthOrder false
noncomputable section
namespace PureShimuraBounds.EffectiveWitnesses
open PureShimura PureShimura.PadicFrobenius PureShimuraBounds.Y
theorem iffExistsCongrPolynomial {R R' : ℕ} {z : ℂ} (h : IsAlgebraicSubringCondition R z) (l : R ≤ R') : IsAlgebraicSubringCondition R' z :=
  h.imp fun _ h => ⟨h.1, h.2.1.trans l, fun i => (h.2.2.1 i).trans (Int.ofNat_le.2 l), h.2.2.2⟩
theorem summableGtNorm {n R R' : ℕ} {L : LieLattice n} (h : MatrixDerivationCondition L R) (l : R ≤ R') : MatrixDerivationCondition L R' :=
  ⟨h.1.trans l, fun i j k => (h.2 i j k).trans (Int.ofNat_le.2 l)⟩
def valuationLePow {X : Prop} {α : Type} {P : α → Prop} (_ : X → ∃ a, P a) := P
class MvPolynomialCarrier_2 extends Sc where
  aevalIdentityValuation : ∀ {D : Dt} {C : D.BaseBaseIsAlgebraicYData} {s K N}, matrixInProof_3.DomIsDomainIsUnitSubringData C s K N → EncArrTopEncData
  derivationRatFunc_2 : Dt → EncArrTopEncData
  lc : EvenAevalIdentityValuationData → Dt → EncArrTopEncData
  mulMemToSubmodule : ∀ S D R, (lc S D).p R → (S.C D).r 3 ≤ R ∧ IsAlgebraicSubringCondition R ((S.C D).ζ 3)
instance : SizedImpl ℂ := ⟨fun z => ⟨(IsAlgebraicSubringCondition · z), iffExistsCongrPolynomial⟩⟩
instance (n : ℕ) : SizedImpl (LieLattice n) := ⟨fun L => ⟨MatrixDerivationCondition L, summableGtNorm⟩⟩
instance (D : Dt) : SizedImpl D.BaseBaseIsAlgebraicYData := ⟨fun C => subringInProof_5 (C.r 3)⟩
instance : SizedImpl (IntermediateField ℚ ℂ) := ⟨fun E => .subringLinearMap fun R => ∃ ζ, IsAlgebraicSubringCondition R ζ ∧ E = .adjoin ℚ {ζ}⟩
instance (n l : ℕ) : SizedImpl (SubgroupZModCondition.SingleSubmoduleSpanCoprimeData n l) := ⟨fun H => subringInProof_5 H.L⟩
instance : SizedImpl matrixInProof_3.DepTauCardDepData := ⟨fun s => subringInProof_5 s.L⟩
instance : SizedImpl submoduleInProof_7 := ⟨fun s => subringInProof_5 s.s⟩
variable [MvPolynomialCarrier_2] {S : EncArrTopEncData} {i j k R : ℕ}
instance : SizedImpl Dt := ⟨fun D => (EncArrTopEncData.subringLinearMap (mvPowerSeries_3 D)).depGt (MvPolynomialCarrier_2.derivationRatFunc_2 D)⟩
instance {D : Dt} (C : D.BaseBaseIsAlgebraicYData) (s K N) : SizedImpl (matrixInProof_3.DomIsDomainIsUnitSubringData C s K N) := ⟨MvPolynomialCarrier_2.aevalIdentityValuation⟩
instance {D : Dt} (C : D.BaseBaseIsAlgebraicYData) : SizedImpl (subgroupInProof_12 D C) := ⟨fun g => (subringInProof_5 g.tosubmoduleInProof_7).depGt ((subringInProof_5 g.H₀).depGt ((subringInProof_5 g.P₀).depGt ((subringInProof_5 g.N₀).depGt
  (.all fun a : g.𝒢 => subringInProof_5 a.1))))⟩
def IsOpenIsConnectedCondition (S : EvenAevalIdentityValuationData) (D : Dt) : EncArrTopEncData := MvPolynomialCarrier_2.lc S D

theorem ackMonoRightMonotoneLe (k R : ℕ) : A k R ≤ ValuationSubringValuationCondition k R := (ack_mono_right 6 : Monotone (ack 6)).iterate_le_of_le Sc.le k R
theorem xMemIntegralBound (R : ℕ) : ContainsSpecialLinearImpl (ValuationSubringValuationCondition 2 R) := (Bd.mvPolynomialOfNat (S := .top) (a := 65536)).le R trivial
theorem powBoundInProof_5 (j R : ℕ) : A j (ValuationSubringValuationCondition 2 R) ≤ ValuationSubringValuationCondition (j + 2) R := (ackMonoRightMonotoneLe j _).trans (addIdentity_45 j 2 R).ge
theorem monoRBound_2 {T U : EncArrTopEncData} (j : ℕ) (h : ∀ R, ContainsSpecialLinearImpl R → T.p R → U.p (A j R)) [x : Bd S T i] : Bd S U (Nat.add (Nat.add j 2) i) :=
  ⟨fun R s => U.mono (h _ (xMemIntegralBound _) (T.mono (x.le R s) (rBound_3 2 _))) ((powBoundInProof_5 j _).trans (addIdentity_45 (j + 2) i R).ge)⟩
theorem natDegreeNeEval_2 {β : Type} {F : β → EncArrTopEncData} {P : β → Prop} (j : ℕ) (o : ∃ c, P c) (h : ∀ R, ContainsSpecialLinearImpl R → S.p R → ∃ c, (F c).p (A j R) ∧ P c)
    [Le (Nat.add j 2) k] : matrixInProof_7 S k F P :=
  .subringLinearMap o fun R s => (h _ (xMemIntegralBound R) (S.mono s (rBound_3 2 R))).imp fun c h => ⟨(F c).mono h.1 ((powBoundInProof_5 j R).trans (monotoneInProof_5 Le.le le_rfl)), h.2⟩
theorem matrixGt_32 {β γ : Type} {F : β → EncArrTopEncData} {G : γ → EncArrTopEncData} {P : β → γ → Prop} (j : ℕ) (o : ∃ c d, P c d)
    (h : ∀ R, ContainsSpecialLinearImpl R → S.p R → ∃ c, (F c).p (A j R) ∧ ∃ d, (G d).p (A j R) ∧ P c d) [Le (Nat.add j 2) k] :
    matrixInProof_7 S k F fun c => matrixInProof_7 S k G (P c) := by
  obtain ⟨c, a, b⟩ := (natDegreeNeEval_2 (S := S) (k := k) (F := fun x : β × γ => (F x.1).depGt (G x.2)) (P := fun x => P x.1 x.2) j
    (let ⟨c, d, h⟩ := o; ⟨(c, d), h⟩) fun R b s => let ⟨c, u, d, v, w⟩ := h R b s; ⟨(c, d), ⟨u, v⟩, w⟩).ex
  exact .intro c.1 (b := ⟨fun R s => (a.le R s).1⟩) (.intro c.2 (b := ⟨fun R s => (a.le R s).2⟩) b)
theorem subringSubalgebra_3 {n l : ℕ} {H : SubgroupZModCondition.SingleSubmoduleSpanCoprimeData n l} {P : ℕ → Prop} (o : ∃ c, P c) (h : subalgebraInProof_2.Sc R H.L → 99 ≤ R → ∃ c ≤ subalgebraInProof_2.subgroupInProof R j, P c) (b : ContainsSpecialLinearImpl R)
    (s : ((subringInProof_5 n).depGt ((subringInProof_5 l).depGt (subringInProof_5 H))).p R) (e : j < 99 := by decide) : ∃ c : ℕ, (subringInProof_5 c).p (A 1 R) ∧ P c :=
  (h s.2.2 (subalgebraInProof_2.rBound_8 b)).imp fun _ h => ⟨h.1.trans (subalgebraInProof_2.ackBound_17 b (e.trans_le (subalgebraInProof_2.rBound_8 b))), h.2⟩
theorem submoduleCompletion_6 : submoduleCompletion (A 9) := ⟨(ack_mono_right 6 : Monotone (ack 6)).iterate 9, fun _ => le_rfl⟩
theorem impCoprimeFactorialOfLt {X : Prop} {P} {e : X = ChevalleyGroups.ForAllDataInProof P} (o : X) (h : subalgebraInProof_2.argInProof_2 (A 9) X e) [Le 11 k] (n l : ℕ) (H : SubgroupZModCondition.SingleSubmoduleSpanCoprimeData n l) (σ : ChevalleyGroups.Std H) :
    matrixInProof_7 ((subringInProof_5 n).depGt ((subringInProof_5 l).depGt ((subringInProof_5 H).depGt S))) k subringInProof_5 fun c => 0 < c ∧ ∀ Λ, P H c Λ :=
  natDegreeNeEval_2 9 ((e ▸ o) n l H σ) fun R b s => h n l H σ R b s.2.2.1
theorem matrixGt_91 {α : Type} {T : α → EncArrTopEncData} {P : α → ℕ → Prop} {s : Set α} (f : s.Finite) (h : ∀ a, matrixInProof_7 (T a) j subringInProof_5 (P a))
    (b : ∀ a ∈ s, Bd S (T a) i) : matrixInProof_7 S (Nat.add j i) subringInProof_5 fun c => ∀ a ∈ s, ∃ c' ≤ c, P a c' :=
  .intro (f.toFinset.sup fun a => (h a).choose) (b := ⟨fun R t => Finset.sup_le fun a m =>
    have := b a (f.mem_toFinset.1 m); (Bd.subInProof_2 (U := T a) (i := j) (T := subringInProof_5 (h a).choose)).le R t⟩) fun a m =>
    ⟨_, Finset.le_sup (f := fun a => (h a).choose) (f.mem_toFinset.2 m), (h a).matrixRelativeInequalityAt⟩
theorem matrixGtUpperBounds {α : Type} [SizedImpl α] {s : Set α} (f : s.Finite) (c : α → ℕ) (b : ∀ a ∈ s, Bd S (subringInProof_5 a) i)
    [h : ∀ a, Bd (S.depGt (subringInProof_5 a)) (subringInProof_5 (c a)) j] : matrixInProof_7 S (Nat.add j i) subringInProof_5 fun z => z ∈ upperBounds (c '' s) :=
  .intro (f.toFinset.sup c) (b := ⟨fun R t => Finset.sup_le fun a m => ((h a).le _ ⟨S.mono t (rBound_3 i R),
    (b a (f.mem_toFinset.1 m)).le R t⟩).trans (addIdentity_45 j i R).ge⟩) fun _ ⟨_, m, e⟩ => e ▸ Finset.le_sup (f.mem_toFinset.2 m)
theorem expBound_7 {β γ : Type} {F : β → EncArrTopEncData} {G : γ → EncArrTopEncData} {P : β → γ → Prop} (h : matrixInProof_7 S k F fun c => matrixInProof_7 S k G (P c)) :
    ∃ c, RelativeInequalityAt S (F c) k ∧ ∃ d, RelativeInequalityAt S (G d) k ∧ P c d := h.ex.imp fun _ h => ⟨h.1, h.2.ex⟩
instance {α : Type} [Fintype α] [Bd S (subringInProof_5 (Fintype.card α + 1)) i] : Bd S (subringInProof_5 (Fintype.card (Option α))) i :=
  .evalIdentity_31 (T := subringInProof_5 (Fintype.card α + 1)) fun _ h => Fintype.card_option.trans_le h
section
variable {n : ℕ} {L : LieLattice n} [Bd S (subringInProof_5 L) i]
instance : Bd S (subringInProof_5 L.c) i := .evalIdentity_31 (T := subringInProof_5 L) fun _ h a b c => Int.ofNat_le.1 (Int.natCast_natAbs _ ▸ h.2 a b c)
instance : Bd S (subringInProof_5 (isKillingDistinct L ℤ).det) (Nat.add (Nat.add 1 2) i) := monoRBound_2 (T := subringInProof_5 L) 1 fun _ b h =>
  ((subalgebraInProof_2.matrixDet_8 (subalgebraInProof_2.rBound_8 b) h.1 (subalgebraInProof_2.Sc.isKillingDistinct h)).mapDomainEqDegree (k := 2) (subalgebraInProof_2.rBound_8 b) (by nlinarith [subalgebraInProof_2.rBound_8 b])).trans
    (subalgebraInProof_2.ackBound_17 b ((by decide : 2 < 99).trans_le (subalgebraInProof_2.rBound_8 b)))
end
section
variable {D : Dt} [Bd S (subringInProof_5 D) i]
instance : Bd S (subringInProof_5 D.L) i := .evalIdentity_31 (T := subringInProof_5 D) fun _ ⟨⟨_, l, h⟩, _⟩ => summableGtNorm h.2.1 l
instance : Bd S (subringInProof_5 D.n) i := .evalIdentity_31 (T := subringInProof_5 D.L) fun _ h => h.1
end
instance {D : Dt} {C : D.BaseBaseIsAlgebraicYData} [x : Bd S (subringInProof_5 C) i] : Bd S (subringInProof_5 (C.r 3)) i := x
instance {Z : EvenAevalIdentityValuationData} {D : Dt} [Bd S (IsOpenIsConnectedCondition Z D) i] : Bd S (subringInProof_5 (Z.C D)) i := .evalIdentity_31 (T := IsOpenIsConnectedCondition Z D) fun _ h => (MvPolynomialCarrier_2.mulMemToSubmodule _ _ _ h).1
instance {Z : EvenAevalIdentityValuationData} {D : Dt} [Bd S (IsOpenIsConnectedCondition Z D) i] : Bd S (subringInProof_5 ((Z.C D).ζ 3)) i := .evalIdentity_31 (T := IsOpenIsConnectedCondition Z D) fun _ h => (MvPolynomialCarrier_2.mulMemToSubmodule _ _ _ h).2
instance {z : ℂ} [Bd S (subringInProof_5 z) i] : Bd S (subringInProof_5 (IntermediateField.adjoin ℚ {z})) i := .evalIdentity_31 (T := subringInProof_5 z) fun R h => ⟨R, le_rfl, z, h, rfl⟩
def AnalyticAtFderivCondition_3 : Prop := matrixInProof_7 .top (mvPolynomialInProof_3 1) subringInProof_5 (valuationLePow fun h : SiegelModularVarieties.GaloisOrbitLemmas.IntermediateFieldIsAlgClosed => h)
instance {n l : ℕ} {H : SubgroupZModCondition.SingleSubmoduleSpanCoprimeData n l} [x : Bd S (subringInProof_5 H) i] : Bd S (subringInProof_5 H.L) i := x
section
variable {s : submoduleInProof_7} [x : Bd S (subringInProof_5 s) i]
instance : Bd S (subringInProof_5 s.s) i := x
instance : Bd S (subringInProof_5 s.H) i := .evalIdentity_31 (T := subringInProof_5 s) fun _ h => show MatrixDerivationCondition s.H.L _ from s.hH.2.1 ▸ h
instance : Bd S (subringInProof_5 s.l) i := .evalIdentity_31 (T := subringInProof_5 s) fun _ h => (subalgebraInProof_2.lLeN s.hH.1).trans h.1
end
section
variable {s : matrixInProof_3.DepTauCardDepData} [x : Bd S (subringInProof_5 s) i]
instance : Bd S (subringInProof_5 s.N) i := .evalIdentity_31 (T := subringInProof_5 s) fun _ h => h.1
instance : Bd S (subringInProof_5 s.L) i := x
instance : Bd S (subringInProof_5 s.m) i := .evalIdentity_31 (T := subringInProof_5 s.N) fun _ h => le_trans (by
  simpa using (Fintype.card_congr s.low).trans_le (Fintype.card_subtype_le _)) h
end
variable {D : Dt} {C : D.BaseBaseIsAlgebraicYData} {g : subgroupInProof_12 D C} [Bd S (subringInProof_5 g) i]
instance : Bd S (subringInProof_5 g.tosubmoduleInProof_7) i := .evalIdentity_31 (T := subringInProof_5 g) fun _ h => h.1
instance : Bd S (subringInProof_5 g.N₀) i := .evalIdentity_31 (T := subringInProof_5 g) fun _ h => h.2.2.2.1
instance : Bd S (subringInProof_5 g.r) i := .evalIdentity_31 (T := subringInProof_5 g.N₀) fun _ h => (Nat.le_of_dvd g.addGtCard.2.1 ((dvd_mul_left _ _).trans g.addGtCard.2.2.1)).trans h
instance : Bd S (subringInProof_5 g.H₀) i := .evalIdentity_31 (T := subringInProof_5 g) fun _ h => h.2.1
instance : Bd S (subringInProof_5 g.l₀) i := .evalIdentity_31 (T := subringInProof_5 g.H₀) fun _ h => (subalgebraInProof_2.lLeN g.derivationEqTop.1).trans h.1
instance : Bd S (subringInProof_5 g.P₀) i := .evalIdentity_31 (T := subringInProof_5 g) fun _ h => h.2.2.1
theorem subringInProof_201 {a} (m : a ∈ g.𝒢) : Bd S (subringInProof_5 a) i := .evalIdentity_31 (T := subringInProof_5 g) fun _ h => h.2.2.2.2 ⟨a, m⟩

end PureShimuraBounds.EffectiveWitnesses
