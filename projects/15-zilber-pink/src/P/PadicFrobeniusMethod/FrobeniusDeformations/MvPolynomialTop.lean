import P.PadicFrobeniusMethod.FrobeniusDeformations.ToLocIsPrincipalOfFG
import P.PadicFrobeniusMethod.EffectiveSizeLevels.AnalyticAtFderivCondition
import P.PadicFrobeniusMethod.FrobeniusProofAssembly.GenSubmoduleSubalgebra
import P.PadicFrobeniusMethod.FrobeniusDeformations.ToLocPowerSeries
import P.PadicFrobeniusMethod.EffectiveSizeLevels.MatrixSubringNat
import P.PadicFrobeniusMethod.FrobeniusDeformations.ExponentiationThreshold
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.EffectiveWitnesses.MvPolynomialCarrier_2]
set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicFrobenius.X
open Matrix Dt K FrobeniusMatrices IsLocalRing MvPowerSeries
open matrixInProof_3 (DenEqvCondition algebraicIndependentEqZero idealEqFinrank EtaleCoordinates Over)
variable {D : Dt} {𝒞 : D.BaseBaseIsAlgebraicYData} {p : ℕ} [Fact p.Prime] {e : padicAlgCl D 𝒞 p}
theorem mvPolynomialInProof_252 {naturalInProof_58 : ℕ} {toLocInProof_3 : PureShimuraBounds.Y.EncArrTopEncData} {Q : ∀ {n l : ℕ}, SubgroupZModCondition.SingleSubmoduleSpanCoprimeData n l → ℕ → ChevalleyGroups.LtImpl l → Prop} (h : ChevalleyGroups.StdMatrixCondition (naturalInProof_36 := naturalInProof_58) (Sₜ := toLocInProof_3) Q) : ExponentiationCondition (naturalInProof_36 := (Nat.mul 30 (Nat.add (PureShimuraBounds.Y.mvPolynomialInProof_3 1) naturalInProof_58))) (Sₜ := toLocInProof_3) fun {_ _ p _} e => ∃ c, c < p ∧ Q e.H c ⊤ :=
  fun _ _ g _ => let (.intro (b := _) c ⟨h0, u⟩) := h _ _ g.H g.hH.1; ⟨c, h0, fun _ _ _ t l => by subst t; exact ⟨c, l, u ⊤⟩⟩
theorem mvPolynomialMono {naturalInProof_58 : ℕ} {toLocInProof_3 : PureShimuraBounds.Y.EncArrTopEncData} {Q : ∀ (_ : ℕ) {n l : ℕ}, SubgroupZModCondition.SingleSubmoduleSpanCoprimeData n l → (Fin l → ℤ) → ChevalleyGroups.LtImpl l → ℕ → Prop} (h : SubalgebraPrimeCondition (naturalInProof_36 := naturalInProof_58) (Sₜ := toLocInProof_3) Q) :
    ExponentiationCondition (naturalInProof_36 := (Nat.mul 810000 (Nat.add (PureShimuraBounds.Y.mvPolynomialInProof_3 2) naturalInProof_58))) (Sₜ := toLocInProof_3) fun {_ _ p _} e => ∃ c, Q p e.H e.μ ⊤ c := PureShimura.PadicFrobenius.X.ExponentiationCondition.up ( (mvPolynomialInProof_252 h).mono fun e ⟨c, l, u⟩ => ⟨c, u _ _ mvPolynomialIsHomogeneous l (finsuppLeN e.tosubmoduleInProof_7)⟩)
theorem mvPolynomialToLoc_2 {naturalInProof_58 : ℕ} {toLocInProof_3 : PureShimuraBounds.Y.EncArrTopEncData} {Q : ∀ {p : ℕ}, Loc p → ℕ → Prop} (h : SubmoduleMatrixCondition_5 (naturalInProof_36 := naturalInProof_58) (Sₜ := toLocInProof_3) Q) : ExponentiationCondition (naturalInProof_36 := (Nat.mul 30 (Nat.add (PureShimuraBounds.Y.mvPolynomialInProof_3 1) naturalInProof_58))) (Sₜ := toLocInProof_3) fun e => ∃ c, Q e.toLoc c :=
  fun _ _ g _ => let (.intro (b := _) c ⟨h0, u⟩) := h g.tosubmoduleInProof_7; ⟨c, h0, fun _ _ e t l => by subst t; exact ⟨c, u _ e.toLoc rfl l⟩⟩
theorem mvPolynomialNat {naturalInProof_58 : ℕ} {toLocInProof_3 : PureShimuraBounds.Y.EncArrTopEncData} {Q : ∀ {D : Dt} {C : D.BaseBaseIsAlgebraicYData} {p : ℕ} [Fact p.Prime], padicAlgCl D C p → ℕ → Prop} (h : SubgroupTopCondition (naturalInProof_36 := naturalInProof_58) (Sₜ := toLocInProof_3) Q) : ExponentiationCondition (naturalInProof_36 := (Nat.mul 30 (Nat.add (PureShimuraBounds.Y.mvPolynomialInProof_3 1) naturalInProof_58))) (Sₜ := toLocInProof_3) fun e => ∃ c, Q e c :=
  fun D C g s => let (.intro (b := _) c ⟨h0, u⟩) := h D C g s; ⟨c, h0, fun p _ e t l => ⟨c, u p e t l⟩⟩
theorem matrixSubring (ty : MvPolynomialTopCondition_4) (nat : MvPolynomialTopCondition_9) (idealIdentity : MvPolynomialTopCondition_6) (fb : MvPolynomialTopCondition_2) (w : SubringCountableCondition) : ExponentiationCondition (naturalInProof_36 := (PureShimuraBounds.Y.mvPolynomialInProof_3 4)) (Sₜ := PureShimuraBounds.Y.EncArrTopEncData.top) submoduleSubmonoidEnd := PureShimura.PadicFrobenius.X.ExponentiationCondition.up ( ((mvPolynomialMono (submoduleInProof_18.matrixSubring ty nat idealIdentity)).depGt ((mvPolynomialMono fb).depGt
  (mvPolynomialInProof_252 ChevalleyGroups.genSubmoduleSubalgebra))).mono fun _ ⟨⟨_, k⟩, ⟨_, f⟩, _, l, r⟩ => ⟨k, f, w, fun F _ A j h => (r F A (subringInProof_56 w l j h)).2.1⟩)
variable {L L' d : ℕ} {a : EtaleCoordinates e.w 𝒞 e.s L} {b : EtaleCoordinates e.w 𝒞 e.s L'} {A B : Type} [CommRing A] [CommRing B] {I : Ideal A} {π : A}
  {x x' x'' : a.R →+* A} {Y Y' G G' k : FlipCondition e.s.N A} {φ : A →+* A} {η : b.R →+* a.R} {g : GL (Fin e.s.N) a.R} {α : FlipCondition D.n ℚ}
namespace submoduleSubmonoidEnd
variable (κ : submoduleSubmonoidEnd e)
include κ
variable (ha : a ∈ e.𝒜 L)
include ha
section
variable (P : RangeIsAlgClosedCondition p I π) (m : distLeAdd (Ideal.span {π}) x x')
include P m
variable (hb : b ∈ e.𝒜 L') (o : Over a b η g α)
include hb o
end
section
variable (P : IsRegularIsAdicCompleteCondition p A) (l : Lift p φ)
include P l
variable (hb : b ∈ e.𝒜 L') (c : d.Coprime p) (h : DenEqvCondition D D d α) (o : Over a b η g α)
include hb c h o
end
variable (hb : b ∈ e.𝒜 L') (o : Over a b η g α)
include hb o
end submoduleSubmonoidEnd
theorem mvPolynomialTop_16 (k : ExponentiationCondition (naturalInProof_36 := (PureShimuraBounds.Y.mvPolynomialInProof_3 4)) (Sₜ := PureShimuraBounds.Y.EncArrTopEncData.top) submoduleSubmonoidEnd) : MvPolynomialTopCondition_45 := PureShimura.PadicFrobenius.SubgroupTopCondition.up ( k.mono fun _ κ _ _ _ ha _ hb _ _ _ _ c h o _ _ _ =>
  ⟨fun _ _ _ P l => κ.mulIff_13 ha P l hb c h o, fun _ _ _ _ P m => κ.idealComapMulAssoc ha P m hb o⟩)
end PureShimura.PadicFrobenius.X
