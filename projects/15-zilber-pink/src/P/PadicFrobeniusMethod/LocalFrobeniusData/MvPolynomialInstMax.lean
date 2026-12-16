import P.PadicFrobeniusMethod.PadicCompleteAlgebras.CompAssocG
import P.PadicFrobeniusMethod.EffectiveSizeLevels.AnalyticAtFderivCondition
import P.PadicFrobeniusMethod.EffectiveSizeLevels.XM
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.EffectiveWitnesses.MvPolynomialCarrier_2]
set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicEtaleCharts
open Matrix PadicFrobenius PadicFrobenius.K PadicFrobenius.A PadicFrobenius.FrobeniusMatrices Dt
open Lie (IsUnitCondition)
open SubgroupZModCondition (SingleSubmoduleSpanCoprimeData)
open matrixInProof_3 (DenEqvCondition algebraicIndependentEqZero idealEqFinrank Over DisjointRenamingCondition)
open Ideal (mem_span_singleton)
section
variable {P : ∀ {D : Dt} {C : D.BaseBaseIsAlgebraicYData} {p : ℕ} [Fact p.Prime], padicAlgCl D C p → ℕ → Prop}
  {Q : ∀ {D : Dt} {C : D.BaseBaseIsAlgebraicYData} {p : ℕ} [Fact p.Prime], padicAlgCl D C p → Prop}
theorem mvPolynomialTop (h : ∀ D C p [Fact p.Prime] (e : padicAlgCl D C p), Top.CastAddCondition D → 3 < p → Q e) : SubgroupTopCondition (naturalInProof_36 := (Nat.mul 30 (PureShimuraBounds.Y.mvPolynomialInProof_3 1))) (Sₜ := PureShimuraBounds.Y.EncArrTopEncData.top) fun e _ => Q e :=
  fun D C _ s => ⟨3, three_pos, fun p _ e _ l => h D C p e s l⟩
theorem mvPolynomialDepGt {naturalInProof_58 subalgebraInProof_285 : ℕ} {toLocInProof_3 subalgebraInProof_284 : PureShimuraBounds.Y.EncArrTopEncData} (h : SubgroupTopCondition (naturalInProof_36 := naturalInProof_58) (Sₜ := toLocInProof_3) P) (k : SubgroupTopCondition (naturalInProof_36 := subalgebraInProof_285) (Sₜ := subalgebraInProof_284) fun e _ => ∀ c, P e c → Q e) : SubgroupTopCondition (naturalInProof_36 := (Nat.mul 30 (Nat.add (Nat.add (PureShimuraBounds.Y.mvPolynomialInProof_3 1) naturalInProof_58) subalgebraInProof_285))) (Sₜ := (toLocInProof_3).depGt (subalgebraInProof_284)) fun e _ => Q e := fun D C g s =>
  let (.intro (b := _) c ⟨_, h⟩) := h D C g s
  let (.intro (b := _) c' ⟨_, k⟩) := k D C g s
  ⟨c + c', by omega, fun p _ e u l => k p e u (by omega) c (h p e u (by omega))⟩
end
theorem mvPolynomialToLoc {naturalInProof_58 : ℕ} {toLocInProof_3 : PureShimuraBounds.Y.EncArrTopEncData} {P : ∀ {p : ℕ}, Loc p → ℕ → Prop} (h : SubmoduleMatrixCondition_5 (naturalInProof_36 := naturalInProof_58) (Sₜ := toLocInProof_3) P) : SubgroupTopCondition (naturalInProof_36 := (Nat.mul 30 (Nat.add (PureShimuraBounds.Y.mvPolynomialInProof_3 1) naturalInProof_58))) (Sₜ := toLocInProof_3) fun e c => P e.toLoc c := fun _ _ g _ =>
  (h g.tosubmoduleInProof_7).instMaxInProof fun _ h => ⟨h.1, fun p _ e u l => h.2 p e.toLoc (congrArg subgroupInProof_12.tosubmoduleInProof_7 u) l⟩
theorem mvPolynomialInstMax {naturalInProof_58 : ℕ} {toLocInProof_3 : PureShimuraBounds.Y.EncArrTopEncData} {P : ∀ (_ : ℕ) {n l : ℕ}, SingleSubmoduleSpanCoprimeData n l → (Fin l → ℤ) → ChevalleyGroups.LtImpl l → ℕ → Prop} (h : SubalgebraPrimeCondition (naturalInProof_36 := naturalInProof_58) (Sₜ := toLocInProof_3) P) :
    SubmoduleMatrixCondition_5 (naturalInProof_36 := (Nat.mul 30 (Nat.add (PureShimuraBounds.Y.mvPolynomialInProof_3 1) naturalInProof_58))) (Sₜ := toLocInProof_3) fun {p} e c => P p e.H e.μ ⊤ c := fun s => (h _ _ s.H s.hH.1).instMaxInProof fun c h => ⟨h.1, fun p e u l => by
  subst u
  exact h.2 ⊤ p e.μ e.v.hp.1 l (singleEqAdd e.tosubmoduleInProof_7)⟩
variable {p : ℕ}
section
variable {R S A B W : Type} [CommRing R] [CommRing S] [CommRing A] [CommRing B] [CommRing W] {m : ℕ} {U V V' T : PadEtaleLamMvPolynomialMvPowerData p W m}
variable (w : valuationSubringInProof_5 p W)
include w
end
section
variable {n l m m' : ℕ} {H : SingleSubmoduleSpanCoprimeData n l} {μ : Fin l → ℤ} {R R' A B : Type} [CommRing R] [CommRing R'] [CommRing A] [CommRing B]
  {a : HasDerivAtCondition n m R} {b : HasDerivAtCondition n m' R'} {g g' G G' G'' : FlipCondition n A} {φ : A →+* A}
end
variable {D : Dt} {𝒞 : D.BaseBaseIsAlgebraicYData} [Fact p.Prime] {e : padicAlgCl D 𝒞 p} {α β : FlipCondition D.n ℚ} {d L L' N : ℕ} {A B : Type} [CommRing A] [CommRing B]
  {a a' : MvPolynomialTotalDegreeCondition e L} {b : MvPolynomialTotalDegreeCondition e L'} {κ : FlipCondition D.n (expAevalIdentity p)} {y : MatrixMvPolynomialCondition D.n ℝ}
end PureShimura.PadicEtaleCharts
