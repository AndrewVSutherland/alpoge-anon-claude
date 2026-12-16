import P.MixedShimuraVarieties.CutOutByForms.SubmoduleCompletionContainsSpecial
import P.MixedShimuraVarieties.MixedShimuraBounds.IterateLeAddSelf
import P.MixedShimuraVarieties.MixedShimuraBounds.FinrankCastPos

set_option autoImplicit false
noncomputable section
namespace MixedShimuraBounds.Q.SubsetInterMaximalTheory
open PureShimura MixedShimura MixedShimura.SubmoduleFinAttributeCandData MvPolynomial PureShimuraBounds.K Set subringInProof_2 AutomorphicForms
open PureShimuraBounds (ContainsSpecialLinearImpl A submoduleCompletion casesZero ElimCardValuationSubringCondition MatrixCardCondition)
open SiegelOptimalBounds (Le E)
open SiegelModularVarieties (IdealIndRenameBindData)
open SiegelModularVarieties.F (isHomogeneousIdentity)
open PureShimuraBounds.K.P (eqvAddSubmonoid)

theorem valuationBound {P : Type} {X V W Z : Set P} {𝓕 : Set (P → ℂ)} {subMembershipSubalgebra : Set P → Prop} (n1 : SiegelModularVarieties.F.submoduleMatrix) (n : SiegelModularVarieties.F.EmptyClosedUnionDimData X 𝓕)
    (o : SiegelModularVarieties.F.Optimal X 𝓕 subMembershipSubalgebra V W) (l : IsLeast {S | subMembershipSubalgebra S ∧ W ⊆ S} Z) : Maximal (fun Y => SiegelModularVarieties.F.Subvariety X 𝓕 Y ∧ Y ⊆ V ∩ Z) W := by
  obtain ⟨-, -, -, n2Impl, toNNRealSubmodule⟩ := n1 _ _ _ n
  refine ⟨⟨o.1, subset_inter o.2.1 l.1.2⟩, fun Y ⟨a, b⟩ c => by_contra fun d => ?_⟩
  have := o.2.2 Y a ⟨c, d⟩ (b.trans inter_subset_left)
  have p := (toNNRealSubmodule W o.1).2 Y a ⟨c, d⟩
  have q := Nat.sInf_le (s := {m | ∃ S, subMembershipSubalgebra S ∧ Y ⊆ S ∧ SiegelModularVarieties.F.dim X 𝓕 S = m}) ⟨Z, l.1.1, b.trans inter_subset_right, rfl⟩
  obtain ⟨S', r1, r2, r⟩ := Nat.sInf_mem (s := {m | ∃ S, subMembershipSubalgebra S ∧ W ⊆ S ∧ SiegelModularVarieties.F.dim X 𝓕 S = m}) ⟨_, Z, l.1.1, l.1.2, rfl⟩
  have := n2Impl _ _ (l.2 ⟨r1, r2⟩)
  unfold SiegelModularVarieties.F.defect at *
  omega
theorem subalgebraInProof_208 {P κ : Type} [Fintype κ] {X V Z : Set P} {Θ : P → κ → ℂ} {R : ℕ} (v : SiegelModularVarieties.F.ClosedImpl X (isHomogeneousIdentity Θ) V) (z : Z ⊆ X) (a : subalgebraInProof_5 Θ R V)
    (b : subalgebraInProof_5 Θ R Z) : subalgebraInProof_5 Θ R (V ∩ Z) := by
  obtain ⟨T, t, rfl⟩ := v
  intro _ x _ x' u ⟨p, m, o⟩
  obtain ⟨q, q1Impl, s, -, q2Impl⟩ := a _ _ _ _ u ⟨p, m.1, o⟩
  obtain ⟨y, y1Impl, s', s1, y2⟩ := b _ _ _ _ u ⟨p, m.2, o⟩
  refine ⟨y, ⟨⟨z y1Impl, fun f i => ?_⟩, y1Impl⟩, s', s1, y2⟩
  obtain ⟨k, Q, h, -, rfl⟩ := t i
  have e : eval x' Q = 0 := by rw [q2Impl, mvPolynomialInProof_2.mvPolynomialIdentity_11 h]; exact mul_eq_zero_of_right _ (q1Impl.2 _ i)
  rw [y2, mvPolynomialInProof_2.mvPolynomialIdentity_11 h] at e
  exact (mul_eq_zero.1 e).resolve_left (pow_ne_zero _ s1)
theorem monomialLeK {g r a b : ℕ} {B : SubmoduleFinAttributeCandData g} {l : B.L r} (h : SubmoduleFinAttributeCandData.TotalDegreeCondition l a) (u : a ≤ b) : SubmoduleFinAttributeCandData.TotalDegreeCondition l b :=
  ⟨h.1.imp fun _ k => ⟨k.1, k.2.trans (Submodule.span_mono fun _ m => ⟨m.1, m.2.imp fun _ v =>
    ⟨fun i j => (v.1 i j).trans (Int.ofNat_le.2 u), v.2⟩⟩)⟩, h.2.imp fun _ k => ⟨k.1.trans u, k.2⟩⟩
theorem instMulIdentityMatrix {P κ : Type} [Fintype κ] {V : Set P} {Θ : P → κ → ℂ} {R R' : ℕ} (h : subalgebraInProof_5 Θ R V) (l : R ≤ R') : subalgebraInProof_5 Θ R' V := eqvAddSubmonoid h l
attribute [local irreducible] PureShimuraBounds.A SiegelOptimalBounds.E
variable (a : SubmoduleFrameSubalgebraEmbGraphData) (coeffEqSign : SubringAddSubmonoidCondition) (colLeSpan : ContainsSpecialLinearCardCondition) (denIsIntegral : IsIntegralFactorialCondition) (detIdentity_2 : ContainsSpecialLinearNcardCondition)
include a coeffEqSign colLeSpan denIsIntegral detIdentity_2
theorem sMemEval {P κ κ' : Type} [Fintype κ] [Fintype κ'] {X V : Set P} {Θ : P → κ → ℂ} {θ : P → κ' → ℂ} (ε : κ' ≃ κ) (eeImpl : ∀ z k, θ z k = Θ z (ε k))
    (ringHomEqMatrix : isHomogeneousIdentity θ = isHomogeneousIdentity Θ) {𝒯} (finsuppAntidiagIffDegree : SiegelModularVarieties.F.ModelInProof X Θ 𝒯) {subMembershipSubalgebra : Set P → Prop} {EncArrTopEncData : Set P → ℕ → Prop} (sub : ∀ Z, subMembershipSubalgebra Z → SiegelModularVarieties.F.ClosedImpl X (isHomogeneousIdentity θ) Z) {F : ℕ → ℕ} {R : ℕ}
    (γ : submoduleCompletion F) (b : ContainsSpecialLinearImpl R) (n : Fintype.card κ' ≤ F^[2] R) (zp : ∀ Q, F^[1] R ≤ Q → MixedSiegelBounds.MvPolynomialNcardCondition X θ subMembershipSubalgebra EncArrTopEncData Q (F Q))
    (hs : ∀ Z ω, ω ≤ F^[8] R → EncArrTopEncData Z ω → subalgebraInProof_5 Θ (F^[9] R) Z) (cl : SiegelModularVarieties.F.ClosedImpl X (isHomogeneousIdentity Θ) V) (v : subalgebraInProof_5 Θ R V) :
    {W | SiegelModularVarieties.F.Optimal X (isHomogeneousIdentity Θ) subMembershipSubalgebra V W}.Finite ∧ {W | SiegelModularVarieties.F.Optimal X (isHomogeneousIdentity Θ) subMembershipSubalgebra V W}.ncard ≤ casesZero F R ∧
      ∀ W, SiegelModularVarieties.F.Optimal X (isHomogeneousIdentity Θ) subMembershipSubalgebra V W → subalgebraInProof_5 Θ (casesZero F R) W := by
  have up : ∀ {m n}, m ≤ n → F^[m] R ≤ F^[n] R := fun h => powBoundInProof_28 γ h R
  have n' := (Fintype.card_congr ε).ge.trans n
  have gp : ElimCardValuationSubringCondition (F^[3] R) (MatrixCardCondition V θ θ) := eqvAddSubmonoid (subringInProof_2.self coeffEqSign (factorialBoundIdentity γ b 2) n n' ε.symm
    (fun p i => by rw [eeImpl, ε.apply_symm_apply]) (instMulIdentityMatrix v (up (m := 0) (by omega)))) (mulBoundInProof γ 1 le_rfl)
  obtain ⟨𝒢, c, g1, g2, decayLog⟩ := indexDistinct_3 coeffEqSign (factorialBoundIdentity γ b 3) (n.trans (up (by omega))) (n.trans (up (by omega))) colLeSpan gp denIsIntegral detIdentity_2 (T := ∅) (fun _ => False.elim)
    (show SiegelModularVarieties.F.ClosedImpl X (isHomogeneousIdentity θ) V by rwa [ringHomEqMatrix]) (fun w m => ⟨w, ⟨m, fun _ => False.elim⟩, 1, one_ne_zero, (one_smul _ _).symm⟩)
    fun p m => ⟨p, m.1, rfl⟩
  have hPowEqMulBound_2 : A 20 (F^[3] R) ≤ F^[6] R := mulBoundInProof γ 3 le_rfl
  obtain ⟨ω, w1Impl, w⟩ := zp _ ((up (n := 3) (by omega)).trans (PureShimuraBounds.AckLeAckLtAckRightTheory.rBound_3 20 _)) 1
    (PureShimuraBounds.K.P.starIdentity ((factorialBoundIdentity γ b 3).trans (PureShimuraBounds.AckLeAckLtAckRightTheory.rBound_3 20 _))) 𝒢 g1 c _ _ g2
  have hLogEqBy_63 : ∀ {j}, Le j (F^[7] R) (A 19 (F^[3] R)) := Le.subInProof_2 (mulBoundInProof γ 4 le_rfl)
  replace w1Impl : ω ≤ F^[8] R := le_trans (by exact_mod_cast w1Impl) (mulEqDiagonal γ b 7 (((hLogEqBy_63.add hLogEqBy_63).add (Le.ackBound (a := 2))).pow (Le.subInProof_2 (powBoundInProof_66 γ hPowEqMulBound_2))))
  rw [← decayLog, ringHomEqMatrix] at w
  refine ⟨w.1, w.2.1.trans (w1Impl.trans (up (n := 99) (by omega))), fun W o => ?_⟩
  obtain ⟨-, Z, z, d⟩ := w.2.2 W o
  have no := (a.G.f.coeffX_2 _ _ _ _ 𝒯 finsuppAntidiagIffDegree).1
  have zeroLocusGt := sub Z z.1.1
  rw [ringHomEqMatrix] at zeroLocusGt
  have k : subalgebraInProof_5 Θ (A 9 (F^[9] R)) W := H.MapBindKerTheory.aevalIdentity_5 a.G.f.submoduleMatrix_13 a.G.f.coeffX_2 colLeSpan _ _ _ _ 𝒯 _ _ _ finsuppAntidiagIffDegree (factorialBoundIdentity γ b 9) (n'.trans (up (by omega)))
    ((a.G.f.submoduleMatrix_13 _ _ _ no).1 _ _ cl zeroLocusGt) (valuationBound a.G.f.submoduleMatrix_13 no o z)
    (subalgebraInProof_208 cl (fun _ m => zeroLocusGt.elim fun _ u => (u.2.le m).1) (instMulIdentityMatrix v (up (m := 0) (by omega))) (hs Z ω w1Impl d))
  exact instMulIdentityMatrix k ((mulBoundInProof γ 1 le_rfl).trans (up (n := 99) (by omega)))
theorem expIdentity_32 : SubringFrameCondition := by
  intro lm F S x ⟨fa, ht, zp⟩ g r M R B lv finiteTypeEqSpec s Θ
  have γ := x.grImpl.tosubmoduleCompletion
  have b := s.1.1
  have up : ∀ {m n}, m ≤ n → F^[m] R ≤ F^[n] R := fun h => powBoundInProof_28 γ h R
  obtain ⟨h, 𝒟, ε, f, e, k⟩ := matrixContainsSpecialLinear a lm fa lv r B
  obtain ⟨t, n, -⟩ := k R _ b finiteTypeEqSpec.2 ((SiegelOptimalBounds.rBound 95 M).trans finiteTypeEqSpec.1) (ackBoundPowBound (m := 0) γ b le_rfl) (matrixInProof_221 s (up (m := 0) (by omega)))
  have hs : ∀ m (l : B.L r) y, IntegralIdentityLogCondition l y → SubmoduleFinAttributeCandData.TotalDegreeCondition l (F^[m + 1] R) → subalgebraInProof_5 Θ (F^[m + 1 + 1] R) (fixedFieldMemIcc M (submoduleSubmodule l y)) := fun m l y c d =>
    instMulIdentityMatrix (Θ := Θ) (ht g M ⟨lv.1, (Nat.factorial_dvd_factorial (SiegelOptimalBounds.monotoneNatOfLeSuccXBoundLe (by omega) _)).trans lv.2⟩ _ f _ (matrixCastNeZero t (up (by omega))) l y c d)
      (powBoundInProof_66 γ le_rfl)
  have eeImpl : ∀ z k, f.aevalIdentity_2.θ z k = Θ z (ε k.1, k.2) := fun x i => congrArg (· * (S.C B.D).θ M x.2 i.2) (e x.1 i.1)
  obtain ⟨𝒯, finsuppAntidiagIffDegree⟩ := h.mod
  refine ⟨fun l y c d => instMulIdentityMatrix (hs 0 l y c (monomialLeK d (up (m := 0) (by omega)))) (up (n := 99) (by omega)), fun V cl v => ?_⟩
  refine sMemEval a coeffEqSign colLeSpan denIsIntegral detIdentity_2 (θ := f.aevalIdentity_2.θ) (EncArrTopEncData := EncArrTopEncData M) (ε.prodCongr (.refl _)) eeImpl (OptimalSubvarieties.matrixInProof_45.formsEqEvalIff (ε.prodCongr (.refl _)) eeImpl _) finsuppAntidiagIffDegree
    (fun Z z => (f.spec.sub Z z).1.1) γ b (n.trans (powBoundInProof_66 γ le_rfl)) (fun Q l => zp g M lv _ f Q (matrixCastNeZero t l)) ?_ cl v
  rintro _ ω u ⟨l, y, c, d, rfl⟩
  exact hs 7 l y c (monomialLeK d u)
end MixedShimuraBounds.Q.SubsetInterMaximalTheory
