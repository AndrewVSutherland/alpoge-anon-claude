import P.PureShimuraVarieties.ShimuraDatumOperations.MinpolyIdentityMvPolynomialCondition
import P.PureShimuraVarieties.LieLattices.SubmoduleMatrixBinaryPolynomial
import P.PureShimuraVarieties.LieLattices.UniformBounds
import P.SiegelModularVarieties.ThetaCharacteristicMaps.GeneralPosition
import P.MumfordTateHeights.SymplecticBlockEmbeddings.LieToR

set_option autoImplicit false
noncomputable section
namespace PureShimura.AdelicGaloisAction
open Matrix Complex MvPolynomial PureShimura.Dt
open SiegelModularVarieties (IdealIndRenameBindData)
open SiegelModularVarieties.F (isHomogeneousIdentity evalDistinct)
open PureShimura.MonodromyFramework (MatrixIsOpenConvexIsConnectedData)

structure ExpSymYData (D : Dt) where
  SrcTgtCoreConditionToRData : D.intermediateFieldMatrix
  wf : ∀ σ y y' u, SrcTgtCoreConditionToRData σ y y' u → y ∈ D.X ∧ y' ∈ D.X ∧ expSym 3 (u 3) 1 ∧
    (∀ N N', 0 < N' → N ∣ N' → expSym N (u N) (u N')) ∧ ∀ N : ℕ, 0 < N → ∀ a,
      expSym N (u N * ad D.L ℤ a) (ad D.L ℤ (u N *ᵥ a) * u N) ∧
        ((∀ x ∈ D.X, ad D.L ℝ x *ᵥ isAdicCompleteIdeal (zeroLocusGt a) = 0) → ∀ i, (N : ℤ) ∣ (u N *ᵥ a - a) i)
  one : ∀ y ∈ D.X, ∀ y' u, SrcTgtCoreConditionToRData (RingEquiv.refl ℂ) y y' u ↔
    ∃ γ ∈ D.subMembership 3, y' = arithmeticAction γ y ∧ ∀ N, 0 < N → expSym N (u N) γ.1
  inv : ∀ σ y y' u, SrcTgtCoreConditionToRData σ y y' u → ∃ u', SrcTgtCoreConditionToRData σ.symm y' y u' ∧ ∀ N, 0 < N → expSym N (u' N * u N) 1
  mul : ∀ σ σ' y y' y'' u u', SrcTgtCoreConditionToRData σ y y' u → SrcTgtCoreConditionToRData σ' y' y'' u' → SrcTgtCoreConditionToRData (σ.trans σ') y y'' fun N => u' N * u N
  tot : ∀ M σ y y' u, 0 < M → 3 ∣ M → SrcTgtCoreConditionToRData σ y y' u → ∀ x ∈ D.X, ∃ x' v, SrcTgtCoreConditionToRData σ x x' v ∧ expSym M (v M) (u M)
section
variable {D D' E : Dt} {n n' : ℕ}
def linExpSym (C : D.BaseBaseIsAlgebraicYData) : ExpSymYData D := ⟨C.SrcTgtCoreConditionToRData, C.wf, C.one, C.inv, C.mul, fun M σ y y' u a b h x hx =>
  ((C.lin M σ y y' u a b h).choose_spec.2 x hx).1⟩
def ExpSymYData.CoreConditionGeneralPosition (T : ExpSymYData D) (σ : ℂ ≃+* ℂ) (u : ℕ → FlipCondition D.n ℤ) (N : ℕ) (x x' : MatrixMvPolynomialCondition D.n ℝ) : Prop :=
  ∃ v, T.SrcTgtCoreConditionToRData σ x x' v ∧ expSym N (v N) (u N)
def ExpSymYData.GeneralPositionArithmeticAction (T : ExpSymYData D) (σ : ℂ ≃+* ℂ) (u : ℕ → FlipCondition D.n ℤ) (B S : Set (MatrixMvPolynomialCondition D.n ℝ)) : Prop :=
  ∀ N, 0 < N → ∀ x ∈ B, ∃ x' ∈ S, T.CoreConditionGeneralPosition σ u N x x'
def submoduleResidueField (D : Dt) (M : ℕ) (W : Set (MatrixMvPolynomialCondition D.n ℝ)) : Prop := SiegelModularVarieties.F.ClosedImpl D.X D.castGtDet W ∧ fixedFieldMemIcc (D.subMembership M) W = W
def EvalDistinctExpSymCondition (T : ExpSymYData D) : Prop := ∀ M σ y y' u, 0 < M → 3 ∣ M → T.SrcTgtCoreConditionToRData σ y y' u → ∀ W, submoduleResidueField D M W → submoduleResidueField D M (evalDistinct (T.CoreConditionGeneralPosition σ u M) W)
structure Wf (D : Dt) (u u' : ℕ → FlipCondition D.n ℤ) : Prop where
  zModIdentity : ∀ N N', 0 < N' → N ∣ N' → expSym N (u N) (u N') ∧ expSym N (u' N) (u' N')
  colIdentity : ∀ N, 0 < N → ∀ a, expSym N (u N * ad D.L ℤ a) (ad D.L ℤ (u N *ᵥ a) * u N) ∧
    expSym N (u' N * ad D.L ℤ a) (ad D.L ℤ (u' N *ᵥ a) * u' N)
  inv : ∀ N, 0 < N → expSym N (u' N * u N) 1 ∧ expSym N (u N * u' N) 1
def SubmoduleParSubalgebraMatrixBindData (u : ℕ → FlipCondition n ℤ) (a a' : MatrixMvPolynomialCondition n ℚ) : Prop := ∃ (d : ℕ) (A A' : MatrixMvPolynomialCondition n ℤ), 0 < d ∧ zeroLocusGt A = (d : ℚ) • a ∧
  zeroLocusGt A' = (d : ℚ) • a' ∧ ∀ N : ℕ, 0 < N → ∀ i, (N : ℤ) ∣ (u N *ᵥ A - A') i
def MatrixCastCondition_2 (u : ℕ → FlipCondition n ℤ) (u₁ : ℕ → FlipCondition n' ℤ) (U : CoeffConstantZeroCondition n) (α β : Matrix (Fin n') (Fin n) ℚ) : Prop :=
  ∃ (d : ℕ) (A B : Matrix (Fin n') (Fin n) ℤ), 0 < d ∧ A.map (Int.cast : ℤ → ℚ) = (d : ℚ) • α ∧
    B.map (Int.cast : ℤ → ℚ) = (d : ℚ) • β ∧ ∀ N : ℕ, 0 < N → ∀ a, zeroLocusGt a ∈ U → ∀ i, (N : ℤ) ∣ ((u₁ N * A - B * u N) *ᵥ a) i
def lamNeZero_2 (D : Dt) {R : Type} [CommRing R] (a b : MatrixMvPolynomialCondition D.n R) : R := a ⬝ᵥ isKillingDistinct D.L R *ᵥ b
def HdImpl (D : Dt) (y : MatrixMvPolynomialCondition D.n ℝ) (a : MatrixMvPolynomialCondition D.n ℚ) : Prop := ad D.L ℝ y *ᵥ isAdicCompleteIdeal a = 0
def SubalgebraMatrixCondition_2 (D D' : Dt) (α : Matrix (Fin D'.n) (Fin D.n) ℚ) : Prop := ∀ x, α * ad D.L ℚ x = ad D'.L ℚ (α *ᵥ x) * α
def subalgebraInProof_9 (D D' : Dt) (U : CoeffConstantZeroCondition D.n) (α : Matrix (Fin D'.n) (Fin D.n) ℚ) (y : MatrixMvPolynomialCondition D.n ℝ) (y₁ : MatrixMvPolynomialCondition D'.n ℝ) : Prop :=
  D.valuationPrimes U y ∧ y₁ ∈ D'.X ∧ ∀ x ∈ U, (∀ x' ∈ U, α *ᵥ (ad D.L ℚ x *ᵥ x') = ad D'.L ℚ (α *ᵥ x) *ᵥ (α *ᵥ x')) ∧
    ad D'.L ℝ y₁ *ᵥ isAdicCompleteIdeal (α *ᵥ x) = matrixInProof_4 α *ᵥ (ad D.L ℝ y *ᵥ isAdicCompleteIdeal x)
variable (e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n)
def degreeOfEqMinpoly {R : Type} (x : MatrixMvPolynomialCondition D.n R) (x' : MatrixMvPolynomialCondition D'.n R) : MatrixMvPolynomialCondition E.n R := Sum.elim x x' ∘ e.symm
def fromBlocksIdentity {R : Type} [Zero R] (A : FlipCondition D.n R) (B : FlipCondition D'.n R) : FlipCondition E.n R := reindex e e (fromBlocks A 0 0 B)
def SubgroupZModCondition_2 : Prop := (∀ (R : Type) [CommRing R] x x', ad E.L R (degreeOfEqMinpoly e x x') = fromBlocksIdentity e (ad D.L R x) (ad D'.L R x')) ∧
  (∀ x x', degreeOfEqMinpoly e x x' ∈ E.X ↔ x ∈ D.X ∧ x' ∈ D'.X) ∧ E.y₀ = degreeOfEqMinpoly e D.y₀ D'.y₀
def ExpSymCondition (T : ExpSymYData D) (T' : ExpSymYData D') (P : ExpSymYData E) : Prop := ∀ σ z z' w, P.SrcTgtCoreConditionToRData σ z z' w ↔ ∃ x y u x' y' u',
  T.SrcTgtCoreConditionToRData σ x y u ∧ T'.SrcTgtCoreConditionToRData σ x' y' u' ∧ z = degreeOfEqMinpoly e x x' ∧ z' = degreeOfEqMinpoly e y y' ∧ ∀ N, 0 < N → expSym N (w N) (fromBlocksIdentity e (u N) (u' N))
def intermediateFieldIdentity {κ κ' : Type} (θ : MatrixMvPolynomialCondition D.n ℝ → κ → ℂ) (θ' : MatrixMvPolynomialCondition D'.n ℝ → κ' → ℂ) (z : MatrixMvPolynomialCondition E.n ℝ) (p : κ × κ') : ℂ :=
  θ (fun i => z (e (.inl i))) p.1 * θ' (fun i => z (e (.inr i))) p.2
def submoduleCompletion (U : CoeffConstantZeroCondition D.n) (α : Matrix (Fin D'.n) (Fin D.n) ℚ) (G : CoeffConstantZeroCondition E.n) : Prop := ∀ z, z ∈ G ↔ ∃ x ∈ U, z = degreeOfEqMinpoly e x (α *ᵥ x)
def Pair (T : ExpSymYData D) (T' : ExpSymYData D') : Prop :=
  ∃ (E : Dt) (e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n) (P : ExpSymYData E), SubgroupZModCondition_2 e ∧ ExpSymCondition e T T' P ∧ EvalDistinctExpSymCondition P
end

def hscalarImpl : Prop := ∀ (A : Type) [AddCommGroup A] (B : A →+ A →+ ℤ) (ρ : A → A), (∀ x y, B x y = B y x) →
  (∀ x, x ≠ 0 → 0 < B x x) → (∀ x y, B (ρ x) (ρ y) = B x y) → (∀ x, ∃ y, ρ x - x = 3 • y) → ∀ x, ρ x = x
def K : Prop := ∀ (D : Dt) u u', Wf D u u' → ∀ U U', SupportMonomialCondition u U U' → Module.finrank ℚ U ≤ Module.finrank ℚ U' ∧
  (∀ V V', SupportMonomialCondition u V V' → SupportMonomialCondition u (U ⊓ V) (U' ⊓ V') ∧ SupportMonomialCondition u (U ⊔ V) (U' ⊔ V')) ∧ SupportMonomialCondition u (D.aevalEqPolynomial U) (D.aevalEqPolynomial U') ∧
  SupportMonomialCondition u' (D.cenImpl U') (D.cenImpl U) ∧ (Module.finrank ℚ U' ≤ Module.finrank ℚ U → SupportMonomialCondition u' U' U ∧
    ∀ N v N', D.AddSubmonoidFormIsHomogeneousData U N v → D.MatrixSubmoduleCondition U' N' → ∃ v', D.AddSubmonoidFormIsHomogeneousData U' N v' ∧ ∀ M, 0 < M → expSym M (u M * v) (v' * u M))
def SubgroupZModCondition : Prop := ∀ (D : Dt) u u', Wf D u u' → (∀ a a', SubmoduleParSubalgebraMatrixBindData u a a' → SubmoduleParSubalgebraMatrixBindData u' a' a ∧ (∀ c : ℚ, SubmoduleParSubalgebraMatrixBindData u (c • a) (c • a')) ∧
    (∀ b b', SubmoduleParSubalgebraMatrixBindData u b b' → SubmoduleParSubalgebraMatrixBindData u (a + b) (a' + b') ∧ SubmoduleParSubalgebraMatrixBindData u (ad D.L ℚ a *ᵥ b) (ad D.L ℚ a' *ᵥ b') ∧ lamNeZero_2 D a b = lamNeZero_2 D a' b' ∧
      (a = b → a' = b')) ∧ (∀ U U', SupportMonomialCondition u U U' → a ∈ U → a' ∈ U') ∧ SrcSubMembershipConstSrcData u u (ad D.L ℚ a) (ad D.L ℚ a') ∧
    ∀ A, a = zeroLocusGt A → ∃ A', a' = zeroLocusGt A' ∧ ∀ N : ℕ, 0 < N → ∀ i, (N : ℤ) ∣ (u N *ᵥ A - A') i) ∧
  (∀ U U' : CoeffConstantZeroCondition D.n, (∀ a ∈ U, ∃ a' ∈ U', SubmoduleParSubalgebraMatrixBindData u a a') → SupportMonomialCondition u U U') ∧
  (∀ a B, SrcSubMembershipConstSrcData u u (ad D.L ℚ a) B → ∃ a', SubmoduleParSubalgebraMatrixBindData u a a' ∧ B = ad D.L ℚ a') ∧
  ∀ α β (Q : Polynomial ℚ), SrcSubMembershipConstSrcData u u α β → SrcSubMembershipConstSrcData u u (Polynomial.aeval α Q) (Polynomial.aeval β Q)
def RankMulVecLinCondition : Prop := ∀ (D D' : Dt) u u' v v' α, Wf D u u' → Wf D' v v' →
  (∀ β, SrcSubMembershipConstSrcData u v α β → β.rank = α.rank ∧ (SubalgebraMatrixCondition_2 D D' α → SubalgebraMatrixCondition_2 D D' β)) ∧ ∀ U U' β, MatrixCastCondition_2 u v U α β → SupportMonomialCondition u U U' →
    (SupportMonomialCondition u' U' U → SupportMonomialCondition v (U.map α.mulVecLin) (U'.map β.mulVecLin) ∧ SupportMonomialCondition v' (U'.map β.mulVecLin) (U.map α.mulVecLin)) ∧
    ∀ V, IsCompl U V → IsCompl U' V → (∀ a ∈ V, SubmoduleParSubalgebraMatrixBindData u a a ∧ ∃ b, SubmoduleParSubalgebraMatrixBindData v (α *ᵥ a) b) →
      ∃ β₁, SrcSubMembershipConstSrcData u v α β₁ ∧ ∀ a ∈ U', β₁ *ᵥ a = β *ᵥ a
def modelInProof_2 : Prop := ∀ (D : Dt) (T : ExpSymYData D) σ y y' u, T.SrcTgtCoreConditionToRData σ y y' u → (∃ u', Wf D u u' ∧ T.SrcTgtCoreConditionToRData σ.symm y' y u' ∧
    ∀ N, 0 < N → ∀ x x', T.CoreConditionGeneralPosition σ u N x x' ↔ T.CoreConditionGeneralPosition σ.symm u' N x' x) ∧
  (∀ γ ∈ D.subMembership 3, ∀ y'' u'', T.SrcTgtCoreConditionToRData σ (arithmeticAction γ y) y'' u'' → ∃ β ∈ D.subMembership 3, y'' = arithmeticAction β y' ∧
    ∀ N, 0 < N → expSym N (u'' N * γ.1) (β.1 * u N)) ∧
  (∀ γ ∈ D.subMembership 3, T.SrcTgtCoreConditionToRData σ y (arithmeticAction γ y') (fun N => γ.1 * u N) ∧ T.SrcTgtCoreConditionToRData σ (arithmeticAction γ y) y' fun N => u N * γ⁻¹.1) ∧
  ∀ M x x', 0 < M → 3 ∣ M → T.CoreConditionGeneralPosition σ u M x x' → (∀ N, N ∣ M → T.CoreConditionGeneralPosition σ u N x x') ∧
    ∀ z z', T.CoreConditionGeneralPosition σ u M z z' → (z ∈ fixedFieldMemIcc (D.subMembership M) {x} ↔ z' ∈ fixedFieldMemIcc (D.subMembership M) {x'})

def ClosedEvalDistinctCondition : Prop := BaseCondition fun D M _ _ θ => ∀ (T : ExpSymYData D) σ y y' u, EvalDistinctExpSymCondition T → T.SrcTgtCoreConditionToRData σ y y' u → ∀ W, SiegelModularVarieties.F.ClosedImpl D.X (isHomogeneousIdentity θ) W →
  SiegelModularVarieties.F.ClosedImpl D.X (isHomogeneousIdentity θ) (evalDistinct (T.CoreConditionGeneralPosition σ u M) W) ∧ (∀ x x', T.CoreConditionGeneralPosition σ u M x x' → (x ∈ W ↔ x' ∈ evalDistinct (T.CoreConditionGeneralPosition σ u M) W)) ∧
    (SiegelModularVarieties.F.Subvariety D.X (isHomogeneousIdentity θ) W → SiegelModularVarieties.F.Subvariety D.X (isHomogeneousIdentity θ) (evalDistinct (T.CoreConditionGeneralPosition σ u M) W)) ∧
    SiegelModularVarieties.F.chains D.X (isHomogeneousIdentity θ) (evalDistinct (T.CoreConditionGeneralPosition σ u M) W) = SiegelModularVarieties.F.chains D.X (isHomogeneousIdentity θ) W
def MvPolynomialAlgebraicNumbers : Prop := ∀ (D : Dt) (C : D.BaseBaseIsAlgebraicYData), EvalDistinctExpSymCondition (linExpSym C)
def logHeightDistinct : Prop := ∀ (D : Dt) (T : ExpSymYData D) σ x' x u U y B, EvalDistinctExpSymCondition T → T.SrcTgtCoreConditionToRData σ x' x u → D.SubSubmoduleCondition U y → x' ∈ B → B ⊆ D.X → D.MvPolynomialEvalCondition_6 B →
  (∀ b ∈ B, ∃ z ∈ fixedFieldMemIcc (D.subMembership 3) (D.submoduleSubmodule U y), T.CoreConditionGeneralPosition σ u 3 b z) →
    ∃ γ ∈ D.subMembership 3, x ∈ arithmeticAction γ '' D.submoduleSubmodule U y ∧ T.GeneralPositionArithmeticAction σ u B (arithmeticAction γ '' D.submoduleSubmodule U y)
def matrixLeSubmodule : Prop := ∀ (D : Dt) (T : ExpSymYData D) σ x' x u U U' B, T.SrcTgtCoreConditionToRData σ x' x u → D.valuationPrimes U x → D.GeneralPositionImpl (D.submoduleSubmodule U x) x →
  x' ∈ B → T.GeneralPositionArithmeticAction σ u B (D.submoduleSubmodule U x) → D.valuationPrimes U' x' → D.MonoFamIsClosedIInterData B U' → SupportMonomialCondition u U' U
def evalNeEvalEval : Prop := ∀ (D : Dt) (T : ExpSymYData D) σ y' y u₀ U y₀, EvalDistinctExpSymCondition T → T.SrcTgtCoreConditionToRData σ y' y u₀ → D.valuationPrimes U y₀ → ∃ U' x' x u,
  D.valuationPrimes U' x' ∧ D.GeneralPositionImpl (D.submoduleSubmodule U y₀) x ∧ T.SrcTgtCoreConditionToRData σ x' x u ∧ SupportMonomialCondition u U' U ∧
    evalDistinct (flip (T.CoreConditionGeneralPosition σ u₀ 3)) (fixedFieldMemIcc (D.subMembership 3) (D.submoduleSubmodule U y₀)) ⊆ fixedFieldMemIcc (D.subMembership 3) (D.submoduleSubmodule U' x')
def TorsionValuationSubringCondition : Prop := ∀ (D : Dt) (T : ExpSymYData D) σ y y' u U, EvalDistinctExpSymCondition T → T.SrcTgtCoreConditionToRData σ y y' u → D.valuationPrimes U y → ∃ U', D.valuationPrimes U' y' ∧
  SupportMonomialCondition u U U' ∧ Module.finrank ℚ U' = Module.finrank ℚ U ∧ D.minpolyIdentity U' y' = D.minpolyIdentity U y ∧
    ∀ x ∈ D.submoduleSubmodule U y, ∃ x' ∈ D.submoduleSubmodule U' y', ∃ v, T.SrcTgtCoreConditionToRData σ x x' v ∧ ∀ N, 0 < N → ∃ γ ∈ D.subMembership 3,
      arithmeticAction γ '' D.submoduleSubmodule U' y' = D.submoduleSubmodule U' y' ∧ expSym N (v N) (γ.1 * u N)

def divisorsImageImage : Prop := ∀ D D' : Dt, ∃ (E : Dt) (e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n), SubgroupZModCondition_2 e
def UniformBoundsCondition (P : ∀ D D' E : Dt, (Fin D.n ⊕ Fin D'.n ≃ Fin E.n) → Prop) : Prop := ∀ D D' E e, SubgroupZModCondition_2 e → P D D' E e
def SubMembershipMemPtsCondition : Prop := UniformBoundsCondition fun D D' E e => (∀ M γ, 3 ∣ M → (γ ∈ E.subMembership M ↔ ∃ a ∈ D.subMembership M, ∃ b ∈ D'.subMembership M, γ.1 = fromBlocksIdentity e a.1 b.1)) ∧
  (∀ (a : memPts D.n) (b : memPts D'.n), ∃ γ : memPts E.n, γ.1 = fromBlocksIdentity e a.1 b.1) ∧ ∀ x ∈ D.X, ∀ x' ∈ D'.X,
    E.co E.y₀ (degreeOfEqMinpoly e x x') = degreeOfEqMinpoly e (D.co D.y₀ x) (D'.co D'.y₀ x') ∧ ∀ g g', E.castGt (fromBlocksIdentity e g g') (degreeOfEqMinpoly e x x') = D.castGt g x * D'.castGt g' x'
def submonoidInProof_3 : Prop := UniformBoundsCondition fun D D' E e => ∀ (T : ExpSymYData D) (T' : ExpSymYData D'), ∃ P : ExpSymYData E, ExpSymCondition e T T' P
def BaseClosedCondition : Prop := UniformBoundsCondition fun D D' E e => ∀ (M : ℕ) (κ κ' : Type) [Fintype κ] [Fintype κ'] (θ : MatrixMvPolynomialCondition D.n ℝ → κ → ℂ) 𝒯
  (θ' : MatrixMvPolynomialCondition D'.n ℝ → κ' → ℂ) finiteSet, 0 < M → 3 ∣ M → D.Base M θ 𝒯 → D'.Base M θ' finiteSet → ∀ W, submoduleResidueField E M W ↔ SiegelModularVarieties.F.ClosedImpl E.X (isHomogeneousIdentity (intermediateFieldIdentity e θ θ')) W
def submoduleInProof_14 : Prop := ∀ (D D' : Dt) (C : D.BaseBaseIsAlgebraicYData) (C' : D'.BaseBaseIsAlgebraicYData), Pair (linExpSym C) (linExpSym C')
def SubmoduleSubmoduleSubmoduleCondition : Prop := ∀ (D : Dt) U y, D.SubSubmoduleCondition U y → ∀ x, x ∈ D.submoduleSubmodule U y ↔ ∃ Y ∈ submoduleInProof_2 U, x = NormedSpace.exp (ad D.L ℝ Y) *ᵥ y
def SubalgebraSubmoduleSubmodule : Prop := ∀ (D D' : Dt) U α y y₁, subalgebraInProof_9 D D' U α y y₁ → ∀ x ∈ D.submoduleSubmodule U y, y₁ + matrixInProof_4 α *ᵥ (x - y) ∈ D'.X
def TypCondition : Prop := UniformBoundsCondition fun D D' E e => (∀ U α, ∃ G, submoduleCompletion e U α G) ∧
  (∀ G : CoeffConstantZeroCondition E.n, (∀ x', degreeOfEqMinpoly e 0 x' ∈ G → x' = 0) → ∃ U α, submoduleCompletion e U α G) ∧ ∀ U α G, submoduleCompletion e U α G →
    Module.finrank ℚ G = Module.finrank ℚ U ∧ (∀ x x', degreeOfEqMinpoly e x x' ∈ submoduleInProof_2 G ↔ x ∈ submoduleInProof_2 U ∧ x' = matrixInProof_4 α *ᵥ x) ∧
    ∀ y y₁, E.valuationPrimes G (degreeOfEqMinpoly e y y₁) ↔ subalgebraInProof_9 D D' U α y y₁
def PairSubalgebraCondition : Prop := ∀ (D D' : Dt) (T : ExpSymYData D) (T' : ExpSymYData D') σ U α y y' u y₁ famZMod_33 v, Pair T T' → subalgebraInProof_9 D D' U α y y₁ →
  T.SrcTgtCoreConditionToRData σ y y' u → T'.SrcTgtCoreConditionToRData σ y₁ famZMod_33 v → ∃ U' β, subalgebraInProof_9 D D' U' β y' famZMod_33 ∧ SupportMonomialCondition u U U' ∧
    Module.finrank ℚ U' = Module.finrank ℚ U ∧ MatrixCastCondition_2 u v U α β ∧ ∀ N, 0 < N → ∀ x ∈ D.submoduleSubmodule U y, ∃ x' ∈ D.submoduleSubmodule U' y',
      T.CoreConditionGeneralPosition σ u N x x' ∧ T'.CoreConditionGeneralPosition σ v N (y₁ + matrixInProof_4 α *ᵥ (x - y)) (famZMod_33 + matrixInProof_4 β *ᵥ (x' - y'))
def MvPolynomialSubgroupCondition : Prop := ∀ D : Dt, (∃ U, IsCompl U (D.cenImpl U) ∧ (∀ a, a ∈ D.cenImpl U ↔ ∀ x ∈ D.X, HdImpl D x a) ∧
    ∀ y ∈ D.X, D.valuationPrimes U y ∧ y ∈ submoduleInProof_2 U ∧ ∀ V, D.valuationPrimes V y → V ≤ U) ∧ ∀ y ∈ D.X, (∀ a, a ∈ D.cenImpl (D.subDep y) ↔ HdImpl D y a) ∧
  (∀ z, ad D.L ℝ y *ᵥ z = 0 → 0 ≤ lamNeZero_2 D z z → z = 0) ∧ ∀ U, D.aevalEqPolynomial U = U → ∀ a ∈ submoduleInProof_2 U, ∀ z ∈ submoduleInProof_2 (D.cenImpl U), lamNeZero_2 D a z = 0
def SubsemiringDepMatrixCondition_4 : Prop := ∀ (D D' : Dt) β, D.subsemiringDep D' β → (matrixInProof_4 β).mulVec '' D.X = D'.X ∧ ∀ M, 0 < M → ∃ M', 0 < M' ∧ M ∣ M' ∧
  ∀ γ ∈ D.subMembership M', ∃ γ' ∈ D'.subMembership M, algebraMapIffMul γ' * β = β * algebraMapIffMul γ
def IooCarrierCondition {D D' : Dt} (T : ExpSymYData D) (T' : ExpSymYData D') (σ : ℂ ≃+* ℂ) (u : ℕ → FlipCondition D.n ℤ) (v : ℕ → FlipCondition D'.n ℤ)
    (α β : Matrix (Fin D'.n) (Fin D.n) ℚ) : Prop :=
  ∀ M, 0 < M → ∃ M', 0 < M' ∧ ∀ x x', T.CoreConditionGeneralPosition σ u M' x x' → T'.CoreConditionGeneralPosition σ v M (matrixInProof_4 α *ᵥ x) (matrixInProof_4 β *ᵥ x')
def YPairCondition : Prop := ∀ (D D' : Dt) (T : ExpSymYData D) (T' : ExpSymYData D') σ α y y' y'' u v, Pair T T' → D.subsemiringDep D' α → T.SrcTgtCoreConditionToRData σ y y' u →
  T'.SrcTgtCoreConditionToRData σ (matrixInProof_4 α *ᵥ y) y'' v → ∃ β, D.subsemiringDep D' β ∧ SrcSubMembershipConstSrcData u v α β ∧ y'' = matrixInProof_4 β *ᵥ y' ∧ IooCarrierCondition T T' σ u v α β

def PolynomialInjOnCondition : Prop := ∀ f : Polynomial ℚ, f ≠ 0 → ∃ P : Polynomial ℚ, Set.InjOn (Polynomial.aeval · P) (f.rootSet ℂ) ∧
  ∀ a ∈ f.rootSet ℂ, Polynomial.aeval a P ≠ 0 ∧ ∀ b ∈ f.rootSet ℂ, a + b ∈ f.rootSet ℂ →
    Polynomial.aeval (a + b) P = Polynomial.aeval a P * Polynomial.aeval b P
def NumberFieldSubfieldCondition_2 : Prop := ∀ (D : Dt), ∀ y ∈ D.X, ∀ a, HdImpl D y a → ∃ (α : FlipCondition D.n ℚ) (Q : Polynomial ℚ), D.subsemiringDep D α ∧ matrixInProof_4 α *ᵥ y = y ∧
  Q.eval 1 = 0 ∧ ad D.L ℚ a = Polynomial.aeval α Q
def SubringSubmoduleConditionCondition : Prop := ∀ (D : Dt) (T : ExpSymYData D) σ y y' u a, Pair T T → T.SrcTgtCoreConditionToRData σ y y' u → HdImpl D y a → ∃ a', HdImpl D y' a' ∧ SubmoduleParSubalgebraMatrixBindData u a a'
def pderivDivisibility {D : Dt} (c : MatrixIsOpenConvexIsConnectedData D) (f : Fin (c.N + 1) → MatrixMvPolynomialCondition D.n ℝ → ℂ) (y : MatrixMvPolynomialCondition D.n ℝ) : ℂ := (Matrix.of fun i => Fin.cons (f i y)
  fun p => fderiv ℂ (fun v => f i (c.pt v)) (c.cd y) (Pi.single p 1) : Matrix (Fin (c.N + 1)) (Fin (c.N + 1)) ℂ).det
def MinpolyIdentityPderivDivisibility : Prop := BaseCondition fun D _ κ _ θ => ∀ c : MatrixIsOpenConvexIsConnectedData D, ∀ y ∈ D.X, c.N = D.minpolyIdentity ⊤ y ∧
  ∃ I : Fin (c.N + 1) → κ, pderivDivisibility c (fun i x => θ x (I i)) y ≠ 0
def SubringPderivDivisibilityCondition : Prop := ∀ (D : Dt) (C : D.BaseBaseIsAlgebraicYData) (c : MatrixIsOpenConvexIsConnectedData D) σ y y' u (M w : ℕ) (ι : Type) (F F' : ι → MatrixMvPolynomialCondition D.n ℝ → ℂ), 0 < M →
  3 ∣ M → C.SrcTgtCoreConditionToRData σ y y' u → (∀ i, D.subringInProof_4 M w (F i) ∧ D.subringInProof_4 M w (F' i)) →
  (∀ x x', C.CoreConditionGeneralPosition σ u M x x' → IdealIndRenameBindData (fun i => σ (F i x)) fun i => F' i x') → ∀ I J : Fin (c.N + 1) → ι,
    σ (pderivDivisibility c (F ∘ I) y) * pderivDivisibility c (F' ∘ J) y' = σ (pderivDivisibility c (F ∘ J) y) * pderivDivisibility c (F' ∘ I) y'
def SL : Prop := ∀ (D : Dt) α, D.subsemiringDep D α → (∀ M, 0 < M → ∃ M', 0 < M' ∧ ∀ k f, D.subringInProof_4 M k f →
    D.subringInProof_4 M' k fun x => f (matrixInProof_4 α *ᵥ x) / D.castGt (α.map (Rat.cast : ℚ → ℂ)) x ^ k) ∧ ∀ c : MatrixIsOpenConvexIsConnectedData D, ∀ y ∈ D.X,
  D.castGt (α.map (Rat.cast : ℚ → ℂ)) y ≠ 0 ∧ AnalyticAt ℂ (fun v => c.cd (matrixInProof_4 α *ᵥ c.pt v)) (c.cd y) ∧ (matrixInProof_4 α *ᵥ y = y →
    ∑ p, fderiv ℂ (fun v => c.cd (matrixInProof_4 α *ᵥ c.pt v)) (c.cd y) (Pi.single p 1) p = (α.map (Rat.cast : ℚ → ℂ) * D.pm y).trace)
def UltrafilterDerivationCondition : Prop := ∀ (D : Dt) (C : D.BaseBaseIsAlgebraicYData) σ α β y y' u, D.subsemiringDep D α → D.subsemiringDep D β → matrixInProof_4 α *ᵥ y = y → matrixInProof_4 β *ᵥ y' = y' →
  C.SrcTgtCoreConditionToRData σ y y' u → IooCarrierCondition (linExpSym C) (linExpSym C) σ u u α β →
    σ (α.map (Rat.cast : ℚ → ℂ) * D.pm y).trace = (β.map (Rat.cast : ℚ → ℂ) * D.pm y').trace
def MeasurableSpaceMeasureCondition_2 : Prop := ∀ (D : Dt) (C : D.BaseBaseIsAlgebraicYData) σ y y' u a a', C.SrcTgtCoreConditionToRData σ y y' u → HdImpl D y a → SubmoduleParSubalgebraMatrixBindData u a a' →
  σ (I * (lamNeZero_2 D y (isAdicCompleteIdeal a) : ℝ)) = I * (lamNeZero_2 D y' (isAdicCompleteIdeal a') : ℝ)
def ModelSubmoduleCondition_4 : Prop := modelInProof_2 → K → SubgroupZModCondition → MvPolynomialSubgroupCondition → submoduleInProof_14 → SubringSubmoduleConditionCondition → MeasurableSpaceMeasureCondition_2 → F.CardMvPolynomialCondition
def CountableConditionCondition : Prop := F.LieSubmoduleCondition → F.LieSubmoduleSubmoduleCondition → F.LieValuationPrimesCondition → F.LieSubmoduleSubmoduleCondition_3 → F.LieClosureCondition → F.C2Impl → modelInProof_2 → K → MvPolynomialAlgebraicNumbers → TorsionValuationSubringCondition → F.CardMvPolynomialCondition → LieValuationPrimesCondition_2
def ModelSubmoduleCondition_5 : Prop := F.LieValuationPrimesCondition → modelInProof_2 → K → SubgroupZModCondition → RankMulVecLinCondition → MvPolynomialSubgroupCondition → SubalgebraSubmoduleSubmodule → submoduleInProof_14 → PairSubalgebraCondition → SubringSubmoduleConditionCondition → MeasurableSpaceMeasureCondition_2 → YUCondition
def HscalarModelCondition : Prop := hscalarImpl → modelInProof_2 → SubgroupZModCondition → MvPolynomialSubgroupCondition → submoduleInProof_14 → SubringSubmoduleConditionCondition → CoreConditionSpanInsertCondition
def ValuationPrimesExpSymCondition : Prop := ∀ (D : Dt) (C : D.BaseBaseIsAlgebraicYData) σ y u U, C.SrcTgtCoreConditionToRData σ y y u → D.valuationPrimes U y → SupportMonomialCondition u U U
def ExpSymSubgroupCondition : Prop := ∀ (D : Dt) (C : D.BaseBaseIsAlgebraicYData) σ y y' u, C.SrcTgtCoreConditionToRData σ y y' u → ∀ z : FlipCondition D.n ℤ,
  (∀ x, z * ad D.L ℤ x = ad D.L ℤ x * z) → ∀ N, 0 < N → expSym N (u N * z) (z * u N)
def SubgroupCanonicalHeightsCondition : Prop := SiegelModularVarieties.F.SubfieldCountableCondition_2 → SiegelModularVarieties.F.subgroupInProof_7 → F.CanonicalHeightsImpl → F.LieSubmoduleSubmoduleCondition_3 → F.SymplecticGroupSubDepCondition → F.LieClosureCondition → F.RelBoundSubmoduleSubmoduleCondition_2 → F.LieArithmeticActionCondition → mvPolynomialInProof_2.CastGtContinuousOnCondition → SubmoduleIsHomogeneousCondition → CharZeroFamCondition → LieValuationPrimesCondition_2 → IsDomainFiniteTypeCondition
def PtsFullCondition : Prop := UniformBoundsCondition fun D D' E e => ∀ (C : D.BaseBaseIsAlgebraicYData) (C' : D'.BaseBaseIsAlgebraicYData) M U α G y y₁, 0 < M → 3 ∣ M → subalgebraInProof_9 D D' U α y y₁ →
  submoduleCompletion e U α G → SiegelModularVarieties.F.Subvariety E.X (isHomogeneousIdentity (intermediateFieldIdentity e (C.θ M) (C'.θ M))) (fixedFieldMemIcc (E.subMembership M) (E.submoduleSubmodule G (degreeOfEqMinpoly e y y₁))) ∧ (D.FiniteDimensionalStarCondition y → D'.FiniteDimensionalStarCondition y₁ →
    SiegelModularVarieties.F.MvPolynomialIsHomogeneousCondition_9 (intermediateFieldIdentity e (C.θ M) (C'.θ M)) SiegelModularVarieties.F.AlgebraicNumbersImpl (fixedFieldMemIcc (E.subMembership M) (E.submoduleSubmodule G (degreeOfEqMinpoly e y y₁))))

def SubmoduleSpanCondition {n : ℕ} (U : CoeffConstantZeroCondition n) (X : ℕ) : Prop := U ≤ Submodule.span ℚ {x ∈ U | ∃ a, x = zeroLocusGt a ∧ ∀ i, |a i| ≤ X}
def matrixInProof_96 (D : Dt) (U V : CoeffConstantZeroCondition D.n) : CoeffConstantZeroCondition D.n := ⨅ x ∈ U, V.comap (ad D.L ℚ x).mulVecLin
def IntermediateFieldMatrixSubmoduleData (D : Dt) (U : CoeffConstantZeroCondition D.n) (t : MatrixMvPolynomialCondition D.n ℤ) (y : MatrixMvPolynomialCondition D.n ℝ) : Prop := zeroLocusGt t ∈ U ∧ ∀ a ∈ U, ad D.L ℚ a *ᵥ zeroLocusGt t = 0 → HdImpl D y a
def SubmoduleSubmoduleCondition_2 : Prop := ∀ D : Dt, ∃ t : MatrixMvPolynomialCondition D.n ℤ, ∀ x ∈ D.X, ‖x‖ ≤ -lamNeZero_2 D (isAdicCompleteIdeal (zeroLocusGt t)) x
def LieCastCondition : Prop := ∀ (D : Dt) t U y N v, (∀ x ∈ D.X, ‖x‖ ≤ -lamNeZero_2 D (isAdicCompleteIdeal (zeroLocusGt t)) x) → D.SubSubmoduleCondition U y → D.AddSubmonoidFormIsHomogeneousData U N v →
  ∃ y₁ ∈ D.submoduleSubmodule U y, IntermediateFieldMatrixSubmoduleData D U (v *ᵥ t) y₁
def MatrixCondition_3 : Prop := ∀ D : Dt, ∃ c : ℕ, ∀ U X, SubmoduleSpanCondition U X → (∀ y, D.SubSubmoduleCondition U y → ∃ N ≤ (X + 2) ^ c, D.MatrixSubmoduleCondition U N) ∧
  ∀ V, SubmoduleSpanCondition V X → SubmoduleSpanCondition (U ⊓ V) ((X + 2) ^ c) ∧ SubmoduleSpanCondition (matrixInProof_96 D U V) ((X + 2) ^ c)
def BSImpl : Prop := ∀ (D : Dt) P P' (c : ℝ), 0 < c → ∃ C : ℝ, ∀ x x' (A B : FlipCondition D.n ℤ) (ν : ℝ), D.KillingFormToSubmoduleCondition P c x → D.KillingFormToSubmoduleCondition P' c x' →
  (SiegelModularVarieties.matrixInProof_33 A)ᵀ * D.summableGtExp x' = D.summableGtExp x * SiegelModularVarieties.matrixInProof_33 B → 0 < ν → (B * A).trace ≤ ν → ∀ i j, |(A i j : ℝ)| ≤ C * ν
def T2Impl : Prop := ∀ (D : Dt) (C : D.BaseBaseIsAlgebraicYData) σ y u U t y₁, C.SrcTgtCoreConditionToRData σ y y u → D.valuationPrimes U y → y₁ ∈ D.submoduleSubmodule U y → IntermediateFieldMatrixSubmoduleData D U t y₁ →
  ∃ t' x v, x ∈ D.submoduleSubmodule U y ∧ C.SrcTgtCoreConditionToRData σ y₁ x v ∧ IntermediateFieldMatrixSubmoduleData D U t' x ∧ lamNeZero_2 D t' t' = lamNeZero_2 D t t
def SpanBoundArithmeticActionCondition : Prop := ∀ (D : Dt) P P' (c : ℝ), 0 < c → ∃ k : ℕ, ∀ y U (X Y : ℕ), D.KillingFormToSubmoduleCondition P c y → D.valuationPrimes U y → D.MatrixSubmoduleCondition U X →
  ∃ S : Finset (MatrixMvPolynomialCondition D.n ℝ), S.card ≤ (X + Y + 2) ^ k ∧ ∀ t, ∀ x ∈ D.submoduleSubmodule U y, ∀ γ ∈ D.subMembership 3, IntermediateFieldMatrixSubmoduleData D U t x → |lamNeZero_2 D t t| ≤ Y →
    D.KillingFormToSubmoduleCondition P' c (arithmeticAction γ x) → arithmeticAction γ x ∈ S
def ArithmeticActionSpanBoundCondition : Prop := ∀ (D : Dt) (C : D.BaseBaseIsAlgebraicYData) k y, C.subalgebraInProof k y → (∀ γ ∈ D.subMembership 3, C.subalgebraInProof k (arithmeticAction γ y)) ∧
  (∀ σ : ℂ ≃+* ℂ, (∀ a ∈ k, σ a = a) → ∃ u, C.SrcTgtCoreConditionToRData σ y y u) ∧ ∀ x (S : Finset (MatrixMvPolynomialCondition D.n ℝ)),
    (∀ σ : ℂ ≃+* ℂ, (∀ a ∈ k, σ a = a) → ∃ x' ∈ S, ∃ v, C.SrcTgtCoreConditionToRData σ x x' v) →
      ∃ k₁, C.subalgebraInProof k₁ x ∧ Module.finrank ℚ k₁ ≤ Module.finrank ℚ k * S.card
def PrimesIntegralIdentityCondition : Prop := ∀ D : Dt, (∀ U t y x, D.valuationPrimes U y → U ≤ D.subDep y → U ≠ ⊥ → x ∈ D.submoduleSubmodule U y → IntermediateFieldMatrixSubmoduleData D U t x → D.subDep x < D.subDep y) ∧
  ∀ y ∈ D.X, (∃ N, D.EncArrTopEncData y N) ∧ ∀ N, D.EncArrTopEncData y N → (∀ γ ∈ D.subMembership 3, D.EncArrTopEncData (arithmeticAction γ y) N) ∧
    ∃ U, D.IntegralIdentityLogCondition U y ∧ D.minpolyIdentity U y = D.sd y ∧ D.MatrixSubmoduleCondition U N
def PrimesSubCondition : Prop := ∀ D : Dt, ∃ k : ℕ, ∀ U y x X N₁, D.SubSubmoduleCondition U y → U ≤ D.subDep y → x ∈ D.submoduleSubmodule U y → D.MatrixSubmoduleCondition U X → D.EncArrTopEncData x N₁ →
  ∃ N, D.EncArrTopEncData y N ∧ N ≤ (X + N₁ + 2) ^ k
def CanonicalHeightsModelCondition : Prop := SubmoduleIsHomogeneousCondition → LieDerivationCondition → F.CanonicalHeightsImpl → F.SymplecticGroupSubDepCondition → modelInProof_2 → SubmoduleSubmoduleCondition_2 → LieCastCondition → T2Impl → SpanBoundArithmeticActionCondition → ArithmeticActionSpanBoundCondition → PrimesIntegralIdentityCondition → PrimesSubCondition → ∀ S, ContainsSpecialLinearPderivCondition S
def SubIffCondition : Prop := SiegelModularVarieties.MumfordTateBounds.AddValuationWithTopCondition → F.LieArithmeticActionCondition → PrimesIntegralIdentityCondition → NumberFieldDifferentiableOnCondition_2

def InjectiveLinearMapCondition {g : ℕ} (D : Dt) (ρ : MatrixMvPolynomialCondition D.n ℚ →ₗ[ℚ] SiegelModularVarieties.matrixSymplecticGroup g ℚ) (π : SiegelModularVarieties.Pt g → MatrixMvPolynomialCondition D.n ℝ) : Prop := Function.Injective ρ ∧
  (∀ A, SiegelModularVarieties.SubringIsHomogeneousOneData A ↔ A ∈ LinearMap.range ρ) ∧ (∀ a, (∃ b, a = zeroLocusGt b) ↔ ∃ B, ρ a = SiegelModularVarieties.derivationInProof B) ∧
  (∀ x x', ρ (ad D.L ℚ x *ᵥ x') = ρ x * ρ x' - ρ x' * ρ x) ∧ Set.BijOn π (SiegelModularVarieties.pNeEval g) D.X ∧
  ∀ τ ∈ SiegelModularVarieties.pNeEval g, SiegelModularVarieties.ofRealIdentity τ = (2 : ℝ) • ∑ i, π τ i • SiegelModularVarieties.toR (ρ (Pi.single i 1))
def DerivationSubringCondition (P : ∀ (g : ℕ) (D : Dt), (MatrixMvPolynomialCondition D.n ℚ →ₗ[ℚ] SiegelModularVarieties.matrixSymplecticGroup g ℚ) → (SiegelModularVarieties.Pt g → MatrixMvPolynomialCondition D.n ℝ) → Prop) : Prop :=
  ∀ g D ρ π, InjectiveLinearMapCondition D ρ π → P g D ρ π
def DerivationCondition_3 : Prop := ∀ g, ∃ (D : Dt) (ρ : MatrixMvPolynomialCondition D.n ℚ →ₗ[ℚ] SiegelModularVarieties.matrixSymplecticGroup g ℚ), ∃ π, InjectiveLinearMapCondition D ρ π
def DerivationCondition : Prop := DerivationSubringCondition fun g D ρ _ => ∀ γ, ArithmeticActionCondition_2 D.L D.y₀ γ → ∃ β : SiegelModularVarieties.submoduleAddSubmonoid g, ∀ a, ρ (algebraMapIffMul γ *ᵥ a) * SiegelModularVarieties.derivationInProof β.1 = SiegelModularVarieties.derivationInProof β.1 * ρ a
def ExpSymArithmeticActionCondition {g : ℕ} {D : Dt} (ρ : MatrixMvPolynomialCondition D.n ℚ →ₗ[ℚ] SiegelModularVarieties.matrixSymplecticGroup g ℚ) (π : SiegelModularVarieties.Pt g → MatrixMvPolynomialCondition D.n ℝ) (T : ExpSymYData D) : Prop := ∀ σ x x' u,
  T.SrcTgtCoreConditionToRData σ x x' u ↔ expSym 3 (u 3) 1 ∧ ∃ τ τ' v, ∃ β : SiegelModularVarieties.submoduleAddSubmonoid g, SiegelModularVarieties.SrcTgtCoreConditionToRData σ τ τ' v ∧ x = π τ ∧ x' = π (SiegelModularVarieties.arithmeticActionImpl β.1 τ') ∧
    ∀ N, 0 < N → ∀ a A B, SiegelModularVarieties.derivationInProof A = ρ (zeroLocusGt a) → SiegelModularVarieties.derivationInProof B = ρ (zeroLocusGt (u N *ᵥ a)) → SiegelModularVarieties.CoreCondition N (β.1 * v N * A) (B * (β.1 * v N))
def SubringSpanBoundCondition : Prop := DerivationSubringCondition fun _ D ρ π => ∃ T : ExpSymYData D, ExpSymArithmeticActionCondition ρ π T ∧ ∀ σ τ τ' v, SiegelModularVarieties.SrcTgtCoreConditionToRData σ τ τ' v → SiegelModularVarieties.CoreCondition 3 (v 3) 1 →
  ∃ u, T.SrcTgtCoreConditionToRData σ (π τ) (π τ') u ∧ ∀ N, 0 < N → ∀ a A B, SiegelModularVarieties.derivationInProof A = ρ (zeroLocusGt a) → SiegelModularVarieties.derivationInProof B = ρ (zeroLocusGt (u N *ᵥ a)) →
    SiegelModularVarieties.CoreCondition N (v N * A) (B * v N)
structure SupportMonomialDegCondition (D : Dt) (M M' k : ℕ) {κ : Type} [Fintype κ] (θ : MatrixMvPolynomialCondition D.n ℝ → κ → ℂ) : Prop where
  isHomogeneousIdentity : 0 < k ∧ 0 < M' ∧ 3 ∣ M ∧ M ∣ M' ∧ ∀ i, D.subringInProof_4 M' k fun y => θ y i
  sep : ∀ y ∈ D.X, ∀ y' ∈ D.X, IdealIndRenameBindData (θ y) (θ y') → y' ∈ fixedFieldMemIcc (D.subMembership M) {y}
  imm : ∀ y, D.MetricBallCondition y → ∀ s : ℂ, (∀ i, deriv (fun t => θ (y t) i) 0 = s * θ (y 0) i) →
    ∀ i, deriv (fun t => D.co D.y₀ (y t) i) 0 = 0
  mvPolynomialIffAeval : ∀ x ∈ D.X, ∃ (j : ℕ) (h : MvPolynomial κ ℂ), 0 < j ∧ h.IsHomogeneous j ∧ eval (θ x) h ≠ 0 ∧ ∀ ε : ℝ, 0 < ε →
    ∃ K ⊆ D.X, IsCompact K ∧ ∀ y ∈ D.X, ε * ‖θ y‖ ^ j ≤ ‖eval (θ y) h‖ → θ y ≠ 0 → y ∈ fixedFieldMemIcc (D.subMembership M') K
def IntermediateFieldDisjointCondition : Prop := ∀ (D : Dt) M M' k (κ : Type) [Fintype κ] (θ : MatrixMvPolynomialCondition D.n ℝ → κ → ℂ), SupportMonomialDegCondition D M M' k θ →
  ∀ W, submoduleResidueField D M W → SiegelModularVarieties.F.ClosedImpl D.X (isHomogeneousIdentity θ) W
def SubmoduleCondition_47 : Prop := UniformBoundsCondition fun D D' E e => ∀ M M' k k' (κ κ' : Type) [Fintype κ] [Fintype κ'] (θ : MatrixMvPolynomialCondition D.n ℝ → κ → ℂ)
  (θ' : MatrixMvPolynomialCondition D'.n ℝ → κ' → ℂ), SupportMonomialDegCondition D M M' k θ → SupportMonomialDegCondition D' M M' k' θ' → SupportMonomialDegCondition E M M' (k * k')
    (intermediateFieldIdentity e (fun x (I : Fin k' → κ) => ∏ j, θ x (I j)) fun x (I : Fin k → κ') => ∏ j, θ' x (I j))
def submoduleInProof_158 : Prop := DerivationSubringCondition fun _ D ρ π => ∀ T, ExpSymArithmeticActionCondition ρ π T → ∀ M, 0 < M → 3 ∣ M → ∃ (M' k r : ℕ) (θ : MatrixMvPolynomialCondition D.n ℝ → Fin r → ℂ),
  SupportMonomialDegCondition D M M' k θ ∧ ∀ σ y y' u, T.SrcTgtCoreConditionToRData σ y y' u → ∃ A : Matrix (Fin r) (Fin r) ℂ,
    ∀ x x', T.CoreConditionGeneralPosition σ u M' x x' → IdealIndRenameBindData (fun i => σ (θ x i)) (A *ᵥ θ x')
def submoduleInProof_10 : Prop := DerivationSubringCondition fun _ _ ρ π => ∀ T, ExpSymArithmeticActionCondition ρ π T → ∀ (D : Dt) (C : D.BaseBaseIsAlgebraicYData), Pair (linExpSym C) T
def ModelDerivationConditionCondition : Prop := modelInProof_2 → K → RankMulVecLinCondition → PairSubalgebraCondition → DerivationCondition_3 → SubringSpanBoundCondition → submoduleInProof_10 → CoreConditionCondition
end PureShimura.AdelicGaloisAction
