import P.PadicFrobeniusMethod.LocalFrobeniusData.Matrix
import P.PadicFrobeniusMethod.EffectiveSizeLevels.AnalyticAtFderivCondition
import P.PadicFrobeniusMethod.LocalFrobeniusData.MvPolynomialTopCondition7
import P.PadicFrobeniusMethod.LocalFrobeniusData.MvPolynomialInstMax
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.EffectiveWitnesses.MvPolynomialCarrier_2]
set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicEtaleCharts.adjoinFiniteDimensional
open Matrix PadicFrobenius PadicFrobenius.K PadicFrobenius.A PadicFrobenius.FrobeniusMatrices Dt MvPolynomial
open Lie (IsUnitCondition)
open matrixInProof_3 (DenEqvCondition algebraicIndependentEqZero idealEqFinrank)
open Ideal (mem_span_singleton)
open Ideal.Quotient (mk)
section
variable {p m : ℕ} {R O W : Type} [CommRing R] [CommRing O] [CommRing W] {U : PadEtaleLamMvPolynomialMvPowerData p W m}
variable (w : valuationSubringInProof_5 p W)
include w
end
variable {p : ℕ} {D : Dt} {𝒞 : D.BaseBaseIsAlgebraicYData} [Fact p.Prime] {e : padicAlgCl D 𝒞 p} {N M : ℕ} {O : Type} [CommRing O] {a a' : MvPolynomialTotalDegreeCondition e (3 * M)}
  {κ : FlipCondition D.n (expAevalIdentity p)}
def MvPolynomialTopCondition_105 : Prop := SubgroupTopCondition (naturalInProof_36 := (PureShimuraBounds.Y.mvPolynomialInProof_3 8)) (Sₜ := PureShimuraBounds.Y.EncArrTopEncData.top) fun {_ _ p _} e _ => PrimeMvPolynomialCondition_3 e fun {L} a => ∀ a' ∈ e.𝒜 L, ∀ N κ (O : Type) [CommRing O] (j : e.W →+* O) x x' Γ, IsRegularIsAdicCompleteCondition p O →
  (idealValuationSubring p O).IsMaximal → matrixPowerSeries e N a a' κ j x x' Γ → PrImpl e a' j x'
theorem valuationSubringToLoc (w : SubringCountableCondition) (epImpl : EtaleIsNoetherianRingCondition) (cl : ValuationSubringCondition_2) (toAffinePoint : PrimeMatrixCondition) (mvPolynomialSubring : ProdSymCondition) (nb : MvPolynomialTopCondition_19) (rtImpl : MvPolynomialTopCondition_22) : MvPolynomialTopCondition_105 := PureShimura.PadicFrobenius.SubgroupTopCondition.up ( mvPolynomialDepGt nb <| mvPolynomialDepGt rtImpl <|
    mvPolynomialTop fun D _ p _ e _ h3 _ ⟨E₀, rtImpl⟩ _ nb M c a m a' m' N κ O _ j x x' Γ pa q h => by
  have valuationSubringInProof_3 := valuationSubringInProof_3 w e.toLoc
  obtain ⟨B, _, i, y, b1Impl, b2Impl, b3Impl, b4Impl⟩ := toAffinePoint p _ a'.R (MvPolynomial (Fin e.s.m) e.W) _ mvPolynomialIsHomogeneous ⟨a'.aevalMemSubmodule_2, a'.tendstoGtCompletion⟩ (mvPolynomialEval_4 a'.etaleLam)
    (MvPolynomial.map (Int.castRingHom _)) (IsRegular.of_ne_zero fun z => valuationSubringInProof_3.2.1.1.ne_zero (C_eq_zero.1 ((map_natCast C p).trans z)))
  let U : supportSup e := ⟨B, i.comp C, fun l => i (X l), b1Impl, by
    rwa [show eval₂Hom (i.comp C) (fun l => i (X l)) = i from ringHom_ext (by simp) (by simp)]⟩
  obtain ⟨z, ⟨z1Impl, rfl⟩, -⟩ := b4Impl O (eval₂Hom j fun l => x' (a'.t l)) x' pa.2 (ringHom_ext' (Subsingleton.elim _ _) (by simp))
  obtain rfl : z.comp U.j = j := RingHom.ext fun r => (DFunLike.congr_fun z1Impl _).trans (eval₂Hom_C _ _ r)
  obtain ⟨s, ε, V, π, c1, c2⟩ := uIdentity_6 valuationSubringInProof_3 mvPolynomialSubring U
  obtain ⟨l, u⟩ := c1 O z pa q
  by_contra n
  refine q.ne_top (Ideal.eq_top_of_isUnit_mem _ (mem_span_singleton.2 ?_) u)
  simpa using existsZModIsOfFinAddOrder valuationSubringInProof_3 epImpl cl a'.etaleLam (xIdentity_51 w m') (U := U) (x := y) (fun l => by simpa using DFunLike.congr_fun b3Impl (X l)) z pa q Empty.elim
    (fun finiteIndexInProof _ => ∃ ξ Γ', SubmonoidExistsSingleCondition (a := a) N a' κ ξ finiteIndexInProof Γ') 1 (fun f k => by
      have := powDivisibility_4 rtImpl c m m' h 1 (rename (Sum.elim (.inr ∘ .inl) Empty.elim) f) fun ξ finiteIndexInProof Γ' o => by
        rw [val, eval₂_rename, Sum.comp_elim]; exact k finiteIndexInProof _ ⟨ξ, Γ', o⟩
      rwa [val, eval₂_rename, Sum.comp_elim, Subsingleton.elim (_ ∘ Empty.elim) Empty.elim] at this) (C (ε l)) fun v v0 _ ⟨_, _, _, _, _, t⟩ => by
      rw [eval₂_C, pow_one]
      by_contra d
      obtain ⟨v', rfl⟩ := (c2 l).2.2 _ v valuationSubringInProof_3.2.1.2 (isUnitInProof_3 valuationSubringInProof_3.2.1 valuationSubringInProof_3.2.2.1 d)
      obtain ⟨z', rfl⟩ := (c2 l).2.2 _ z pa.2 u
      obtain ⟨-, -, E, E', -, o, -⟩ := t
      refine n ⟨_, _, _, o, fun r k => (((nb M c a' m').1 r k).2 _ (V l).j ((π l).comp y) (V l).pad (c2 l).2.1).imp fun g hg => ⟨?_, ?_⟩⟩
      · exact congrArg e.ι ((DFunLike.congr_fun (((c2 l).1.jjImpl v').symm.trans v0) g).symm.trans (congrArg v' hg))
      · exact (congrArg z' hg).symm.trans (DFunLike.congr_fun ((c2 l).1.jjImpl z') g).symm)
def MvPolynomialTopCondition_176 : Prop := SubgroupTopCondition (naturalInProof_36 := (PureShimuraBounds.Y.mvPolynomialInProof_3 27)) (Sₜ := PureShimuraBounds.Y.EncArrTopEncData.top) fun {D _ p _} e _ => PrimeMvPolynomialCondition_3 e fun {L} a => ∀ a₁ ∈ e.𝒜 L, ∀ a₂ ∈ e.𝒜 L, ∀ N, ∀ κ₁ ∈ existsSingle D p 3, ∀ κ₂ ∈ existsSingle D p 3,
  ∀ (U : supportSup e) x x₂ Γ, AddSubgroupDiffDifferentiableData a N a₂ κ₂ U x x₂ Γ → ∀ z ∈ U.mvPowerSeries_2, ∀ x₁ Γ₁ g, IsUnit g → Γ.map z = g * Γ₁ → SubmonoidExistsSingleCondition N a₁ κ₁ (z.comp x) x₁ Γ₁ →
    matrixPowerSeries e 0 a₁ a₂ (κ₂ * κ₁⁻¹) (.id _) x₁ (z.comp x₂) g
theorem compElim (isHomogeneousIdentity : MvPolynomialTopCondition_17) (on : MvPolynomialTopCondition_77) : MvPolynomialTopCondition_176 := PureShimura.PadicFrobenius.SubgroupTopCondition.up ( mvPolynomialDepGt isHomogeneousIdentity <| mvPolynomialDepGt on <|
    mvPolynomialTop fun D C p _ e _ h3 _ on _ isHomogeneousIdentity M countableMvPolynomial a m a₁ m₁ a₂ m₂ N κ₁ k₁ κ₂ k₂ U x x₂ Γ F₂ z s x₁ Γ₁ g u eg ⟨α, y, o, t⟩ => by
  obtain ⟨α₂, y₂, -, t₂⟩ := (isHomogeneousIdentity M countableMvPolynomial a m a₂ m₂ N κ₂ U x x₂ _ F₂).2.2.2.2.1 _ (ringHomCompAssocEq s)
  obtain ⟨d, β, β', τ, h, cd, hb, hb', rfl, oneMemPow, -, -, -, powBoundInProof_18⟩ := id o
  obtain ⟨t1, t2, E, E₁, v, v₁, w₁⟩ := id t
  obtain ⟨γ₀, -, t₂⟩ := existsSubMembership_2 (fun _ => existsSingleNormNonneg k₂) t₂ v
  obtain ⟨-, s2, E', E₂, v', v₂, w₂⟩ := id t₂
  have l : 3 ∣ 3 * M := dvd_mul_right _ _
  rw [eIdentity_3 h3 l v' v, RingHom.coe_comp, ← Matrix.map_map, eg, Matrix.map_mul, Matrix.map_mul, Matrix.mul_assoc, ← w₁, Matrix.mul_smul,
    ← Matrix.mul_assoc] at w₂
  replace w₂ := smul_right_injective _ (pow_ne_zero _ (Nat.cast_ne_zero.2 (by omega))) w₂
  obtain ⟨γ, k, q⟩ := (on N β ⟨d, cd, hb⟩).2 _ _ ((on N β ⟨d, cd, hb⟩).1 α o t1 (matrixEqv l k₁ t))
    ⟨matrixEqv l k₂ t₂, M, countableMvPolynomial, a, m, a₂, m₂, U, x, x₂, _, F₂.continuousAtGt (isSymmInProof s2), z, s, monoInProof_7 (isSymmInProof s2) t₂⟩
    M countableMvPolynomial a₁ m₁ M countableMvPolynomial a₂ m₂ _ _ E₁ E₂ _ v₁ v₂ (u.map e.ι.mapMatrix) w₂
  rw [q] at s2 v₂ w₂
  rw [mulIdentity_6, mulIdentityMatIdentityEq oneMemPow powBoundInProof_18] at v₂
  refine elimMapPow ⟨algebraMapIffMul γ, _, ofRealIdentity_14 cd hb' k, subMembershipAddIff k, ?_, E₁, E₂, mulIdentityMatIdentityEq oneMemPow powBoundInProof_18 ▸ v₁, v₂, ?_⟩
  · have := expSym_7 (iffSubZeroCastOne.1 k₁.2.2) (expSym_2 (mulSubZeroLeOne (fun _ => matrixInProof_127 γ) (isSymmInProof t2)) (matrixIdentity_17 (p := p) (algebraMapIffMul γ) α ▸ s2))
    rwa [mul_assoc, mulEqOne_4 h3 k₁.1, mul_one] at this
  · have := congrArg (fun x : subringInProof_4 e => x * idealEqFinrank α⁻¹) w₂
    simp only [castEqMatrix, Matrix.mul_assoc, mulEqOne_7 t1, Matrix.mul_one] at this
    exact (one_smul _ _).trans this)
end PureShimura.PadicEtaleCharts.adjoinFiniteDimensional
