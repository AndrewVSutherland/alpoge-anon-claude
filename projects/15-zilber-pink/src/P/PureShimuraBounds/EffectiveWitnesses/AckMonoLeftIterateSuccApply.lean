import P.PureShimuraBounds.EffectiveWitnesses.AckAckSuccSucc
import P.PureShimuraBounds.AlgebraicPointConditions.ExplicitConstantsFormCondition

set_option autoImplicit false
namespace PureShimuraBounds.J
open PureShimura
variable {m m' i i' : ℕ} {F G : Sc} {X : Sc → Prop} {S : EvenAevalIdentityValuationData}
theorem morMatrixGt (G : Sc) : casesZero^[0] G = G := rfl
theorem i1Impl (G : Sc) : casesZero^[1] G = casesZero G := by rw [Function.iterate_one]
theorem i2Impl (G : Sc) : casesZero^[2] G = casesZero (casesZero G) := by rw [Function.iterate_succ_apply', i1Impl]
theorem i3Impl (G : Sc) : casesZero^[3] G = casesZero (casesZero (casesZero G)) := by rw [Function.iterate_succ_apply', i2Impl]
theorem i4Impl (G : Sc) : casesZero^[4] G = casesZero (casesZero (casesZero (casesZero G))) := by rw [Function.iterate_succ_apply', i3Impl]
theorem frameInProof.mulEqDiagonal (k : ℕ) (T : Sc → Sc) (e : ∀ G, T G = casesZero^[k] G) (h : ∀ F, submoduleCompletion F → B m ≤ F → X (T (casesZero^[i] F))) : frameInProof m (k + i) X :=
  .starIdentity_4 k fun F g l => e _ ▸ h F g l
theorem frameInProof.mvPolynomialPolynomial_2 (h : frameInProof m i X) (g : submoduleCompletion F) (l : B m' ≤ F) (i' k : ℕ) (T : Sc → Sc) (e : ∀ G, T G = casesZero^[k] G) (a : m ≤ m' := by decide)
    (b : i ≤ k + i' := by decide) : X (T (casesZero^[i'] F)) := by
  rw [e, ← Function.iterate_add_apply]; exact h.at g l _ a b
theorem frameInProof.uniformPoints_19 (M : MonoFamIsClosedIInterData X) (k j : ℕ) (T : Sc → Sc) (e : ∀ G, T G = casesZero^[k] (PureShimuraBounds.mvPolynomialPolynomial (casesZero^[j] G)))
    (h : ∀ F, submoduleCompletion F → B m ≤ F → X (T (casesZero^[i] F))) (a : 6 ≤ m := by decide) (b : j + i ≤ 999 := by decide) : frameInProof (m + 1) k X :=
  .mvPolynomialPolynomial M k (fun g => by rw [Function.iterate_add_apply, ← e]; exact h _ g le_rfl) a b
theorem frameInProof.existsCastSubmatrix (h : ∀ F G, submoduleCompletion F → B m ≤ F → (∀ R, PureShimuraBounds.mvPolynomialPolynomial (casesZero (casesZero^[i] F)) R ≤ G R) → X G) (a : 6 ≤ m := by decide)
    (b : i + 1 ≤ 999 := by decide) : frameInProof (m + 1) 0 X := fun G _ l =>
  h _ G (submoduleCompletion_7 a) le_rfl (by have := (monotoneIterateOfIdLeLtAckRight_3 a b).B.trans l; rwa [Function.iterate_succ_apply'] at this)
theorem use {P : Prop} (m : ℕ) (h : ∀ F, F = B m → submoduleCompletion F → B m ≤ F → P) (a : 6 ≤ m := by decide) : P := h _ rfl (submoduleCompletion_7 a) le_rfl

theorem coeffGtLePow {K : Type} [CommRing K] {a b : ℕ} {z : K} (h : IsAlgebraicSubringCondition a z) (l : a ≤ b) : IsAlgebraicSubringCondition b z :=
  let ⟨P, p, d, c, e⟩ := h; ⟨P, p, d.trans l, fun i => (c i).trans (by exact_mod_cast l), e⟩
theorem dimBound_39 {K α : Type} [Field K] {T : intermediateFieldInProof K} [LstSubgroupCondition K α] {a b : ℕ} {P : T.W → α → Prop} (h : EqvAddSubmonoidCondition T a P) (l : a ≤ b) : EqvAddSubmonoidCondition T b P :=
  fun w x w' x' e => h w x w' x' fun P Q p q => e P Q ⟨p.1.trans l, fun μ => coeffGtLePow (p.2 μ) l⟩ ⟨q.1.trans l, fun μ => coeffGtLePow (q.2 μ) l⟩
theorem dimBound_3 {D : Dt} {a b : ℕ} (h : mvPowerSeries_3 D a) (l : a ≤ b) : mvPowerSeries_3 D b :=
  ⟨h.1.trans l, ⟨h.2.1.1.trans l, fun i j k => (h.2.1.2 i j k).trans (by exact_mod_cast l)⟩, fun j => coeffGtLePow (h.2.2 j) l⟩
theorem explicitInequalities_6 (h : ExplicitInequalitiesImpl F S) (l : ∀ R, ContainsSpecialLinearImpl R → F R ≤ G R) : ExplicitInequalitiesImpl G S :=
  ⟨fun D M R s v => let n := h.nm D M R s v; let e := l R s.1
    ⟨n.r.trans e, n.bs.imp fun _ k => ⟨k.1.trans e, k.2⟩, n.one, coeffGtLePow n.ζ e, n.sc⟩,
   fun D D' α z M M' R s s' v v' a b c => dimBound_39 (h.grImpl D D' α z M M' R s s' v v' a b c) (l R s.1)⟩

def GaussianRealDistCondition (S : EvenAevalIdentityValuationData) : Prop := ExplicitInequalitiesImpl subfieldInProof_4 S ∧ ∀ D, SubfieldExplicitInequalities (S.C D)
theorem cardIdentity (h : frameInProof m i GeneralTypeCardCondition) (a : 6 ≤ m ∧ m ≤ 11 := by decide) (b : i ≤ 999 := by decide) : GeneralTypeCardCondition subfieldInProof_4 :=
  (h _ (submoduleCompletion_7 a.1) le_rfl).imp fun _ n => explicitInequalities_6 n fun R r => (fin a.1 b R r).trans (ack_mono_left R (by omega))
theorem localResolutionDataNeZero (n : GaussianRealDistCondition S) : frameInProof 13 0 fun F => ExplicitInequalitiesImpl F S := fun _ _ l => explicitInequalities_6 n.1 fun R _ => (ackBound_30 13 R).trans (l R)
theorem submoduleCompletionSubring : frameInProof 13 0 SubmoduleCompletionPairIdentityData := fun _ g l => ⟨g, fun R => (ackBound_30 13 R).trans (l R)⟩
theorem linearIndependentInProof (e : F = B m) (i : ℕ) (a : 6 ≤ m ∧ m ≤ 16 := by decide) (b : i ≤ 999 := by decide) (R : ℕ) (r : ContainsSpecialLinearImpl R) :
    casesZero^[i] F R ≤ ack 18 R := e ▸ (fin a.1 b R r).trans (ack_mono_left R (by omega))
end PureShimuraBounds.J
