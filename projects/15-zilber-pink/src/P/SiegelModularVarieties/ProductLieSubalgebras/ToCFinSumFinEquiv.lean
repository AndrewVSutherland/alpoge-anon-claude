import P.SiegelModularVarieties.ProductLieSubalgebras.CastAddNatAdd
import P.SiegelModularVarieties.ProductLieSubalgebras.FamGtSym
import P.SiegelModularVarieties.ProductLieSubalgebras.MvPolynomialSubgroupCondition2
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.ThetaGaloisOrbits
open Matrix Complex Filter Topology Metric SiegelModularVarieties SiegelModularVarieties.GaloisOrbitLemmas
open SiegelModularVarieties.SequenceOfBlowupsCondition (nonUnitalSubalgebra submoduleInProof_9 sym isTranscendenceBasisEqTrdeg submoduleInProof_11 submoduleInProof_13 castAddNatAdd castMatrix castMatrixMatrix ZModTailDistSigData inrIdentitySubmodule inrIdentity MvPolynomialSubgroupMemZeroLocusData HsInProof)
open MvPolynomial (eval)
open SiegelModularVarieties.InrInlCondition
open SiegelModularVarieties.SequenceOfBlowupsCondition (PderivGtCondition)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

def powIdentity_2 {R : Type} [Zero R] {m n : ℕ} (A B : Matrix (Fin m) (Fin n) R) : Matrix (Fin (m + m)) (Fin (n + n)) R :=
  (fromBlocks A 0 0 B).submatrix finSumFinEquiv.symm finSumFinEquiv.symm
section
variable {R R' : Type} [CommRing R] [CommRing R'] {m n k : ℕ}
theorem powIdentityIdentity_10 (A B : Matrix (Fin m) (Fin n) R) (C D : Matrix (Fin n) (Fin k) R) : powIdentity_2 A B * powIdentity_2 C D = powIdentity_2 (A * C) (B * D) := by
  simp [powIdentity_2, fromBlocks_multiply]
theorem powIdentityEqOne : powIdentity_2 (1 : Matrix (Fin m) (Fin m) R) 1 = 1 := by simp [powIdentity_2]
theorem mvPolynomialPrime (A B : Matrix (Fin m) (Fin n) R) (f : R → R') (h : f 0 = 0) : (powIdentity_2 A B).map f = powIdentity_2 (A.map f) (B.map f) := by
  rw [powIdentity_2, powIdentity_2, ← submatrix_map, fromBlocks_map, Matrix.map_zero _ h]
theorem powIdentityIdentity_7 (A B : Matrix (Fin m) (Fin n) R) : (powIdentity_2 A B)ᵀ = powIdentity_2 Aᵀ Bᵀ := by simp [powIdentity_2, fromBlocks_transpose]
theorem powIdentityIdentity_5 (A B C D : Matrix (Fin m) (Fin n) R) : powIdentity_2 A B + powIdentity_2 C D = powIdentity_2 (A + C) (B + D) := by
  ext a b
  simp only [powIdentity_2, Matrix.add_apply, submatrix_apply]
  rcases finSumFinEquiv.symm a with a | a <;> rcases finSumFinEquiv.symm b with b | b <;> simp
theorem powIdentityIdentity_2 (c : R) (A B : Matrix (Fin m) (Fin n) R) : c • powIdentity_2 A B = powIdentity_2 (c • A) (c • B) := by
  ext a b
  simp only [powIdentity_2, Matrix.smul_apply, submatrix_apply]
  rcases finSumFinEquiv.symm a with a | a <;> rcases finSumFinEquiv.symm b with b | b <;> simp
theorem powIdentityIdentity_6 (A B : Matrix (Fin m) (Fin n) R) : -powIdentity_2 A B = powIdentity_2 (-A) (-B) := by
  simpa using powIdentityIdentity_2 (-1) A B
theorem powIdentityIdentity_9 {A B : Matrix (Fin m) (Fin m) ℝ} (hA : A.PosDef) (hB : B.PosDef) : (powIdentity_2 A B)⁻¹ = powIdentity_2 A⁻¹ B⁻¹ :=
  inv_eq_right_inv (by rw [powIdentityIdentity_10, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 hA.isUnit),
    mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 hB.isUnit), powIdentityEqOne])
end
theorem castAddIdentity_3 (j : Bool) (i : Fin g) : ixImpl j (Fin.castAdd r i) = Fin.castAdd (r + r) (supIdentity j i) := by
  cases j <;> simp [ixImpl, elimBoxEq, supIdentity]
theorem natAddIdentity_7 (j : Bool) (i : Fin r) : ixImpl j (Fin.natAdd g i) = Fin.natAdd (g + g) (supIdentity j i) := by
  cases j <;> simp [ixImpl, elimBoxEq, supIdentity]
theorem injectiveInProof_18 (j : Bool) : Function.Injective (ixImpl (g := g) (r := r) j) := fun a b h => by
  cases j <;> simpa [ixImpl] using h
theorem condIdentity_3 (A B : Pt (g + r)) (i j : Bool) (a b : Fin (g + r)) :
    boundedDegreeMembership A B (ixImpl i a) (ixImpl j b) = if i = j then cond j B A a b else 0 := by
  cases i <;> cases j <;> simp [boundedDegreeMembership, ixImpl]
theorem mEqPowIdentity {R : Type} [Zero R] {m n : ℕ} {M : Matrix (Fin (m + m)) (Fin (n + n)) R} {A B : Matrix (Fin m) (Fin n) R}
    (h : ∀ i j a b, M (supIdentity i a) (supIdentity j b) = if i = j then cond j B A a b else 0) : M = powIdentity_2 A B := by
  ext a b
  obtain ⟨a, rfl⟩ := finSumFinEquiv.surjective a
  obtain ⟨b, rfl⟩ := finSumFinEquiv.surjective b
  simp only [powIdentity_2, submatrix_apply, Equiv.symm_apply_apply]
  rcases a with a | a <;> rcases b with b | b
  exacts [h false false a b, h false true a b, h true false a b, h true true a b]
theorem submatrixIdentityEq (A B : Pt (g + r)) : rankLeMinpoly (boundedDegreeMembership A B) = powIdentity_2 (rankLeMinpoly A) (rankLeMinpoly B) := mEqPowIdentity fun i j a b => by
  rw [rankLeMinpoly, submatrix_apply, ← castAddIdentity_3, ← castAddIdentity_3, condIdentity_3]; cases j <;> rfl
theorem morGtToRowsEq {A B : Pt (g + r)} (hA : A ∈ detEqUniv g r) (hB : B ∈ detEqUniv g r) : ssImpl (boundedDegreeMembership A B) = powIdentity_2 (ssImpl A) (ssImpl B) := by
  have e1 : zzImpl (boundedDegreeMembership A B) = powIdentity_2 (zzImpl A) (zzImpl B) := mEqPowIdentity fun i j a b => by
    rw [zzImpl, submatrix_apply, ← castAddIdentity_3, ← natAddIdentity_7, condIdentity_3]; cases j <;> rfl
  have e2 : (boundedDegreeMembership A B).submatrix (Fin.natAdd (g + g)) (Fin.natAdd (g + g)) =
      powIdentity_2 (A.submatrix (Fin.natAdd g) (Fin.natAdd g)) (B.submatrix (Fin.natAdd g) (Fin.natAdd g)) := mEqPowIdentity fun i j a b => by
    rw [submatrix_apply, ← natAddIdentity_7, ← natAddIdentity_7, condIdentity_3]; cases j <;> rfl
  have e3Impl : matrixInProof_12 (morGt (boundedDegreeMembership A B)).toRows₂ = powIdentity_2 (matrixInProof_12 (morGt A).toRows₂) (matrixInProof_12 (morGt B).toRows₂) := by
    simp only [morGt, toRows₂_fromRows]
    rw [submatrixIdentityEq, e1, mvPolynomialPrime _ _ im rfl, mvPolynomialPrime _ _ im rfl, powIdentityIdentity_9 (A := (rankLeMinpoly A).map im) (B := (rankLeMinpoly B).map im) hA.2.2 hB.2.2,
      powIdentityIdentity_10, powIdentityIdentity_6, matrixInProof_12, mvPolynomialPrime _ _ ofReal rfl]
    rfl
  rw [ssImpl, e1, e2, e3Impl, powIdentityIdentity_7, powIdentityIdentity_7, powIdentityIdentity_10, powIdentityIdentity_10, powIdentityIdentity_5, powIdentityIdentity_2, powIdentityIdentity_5]
  rfl
theorem lamIdentity_31 (lam : ℝ) (T : Pt ((g + g) + (r + r))) (j : Bool) :
    (up lam T).submatrix (ixImpl j) (ixImpl j) = up lam (T.submatrix (ixImpl j) (ixImpl j)) :=
  aEqB_74 (fun i b => by simp [up, castAddIdentity_3]) (fun i b => by simp [up, castAddIdentity_3]) fun a b => by
    simp [up, natAddIdentity_7, Matrix.one_apply, supIdentityIff]
theorem condIdentity_5 {R : Type} [Zero R] (A B : matrixSymplecticGroup (g + r) R) (i j : Bool) (p q : idealMvPowerSeries_2 (g + r)) :
    rootMultiplicityEqD A B (Sum.map (ixImpl i) (ixImpl i) p) (Sum.map (ixImpl j) (ixImpl j) q) = if i = j then cond j B A p q else 0 := by
  cases i <;> cases j <;> rcases p with p | p <;> rcases q with q | q <;> simp [rootMultiplicityEqD, ixImpl]
theorem coeffMembershipIdentity_9 (A : Bool → matrixSymplecticGroup (g + r) ℤ) : coeffMembership (rootMultiplicityEqD (A false) (A true)) = fromBlocksSubmatrix fun j => coeffMembership (A j) :=
  aEqB_57 fun i j p q => by
    have e : ∀ (j : Bool) (p : nonUnitalSubalgebra g), Sum.map (Fin.castAdd (r + r)) (Fin.castAdd (r + r)) (matrixInProof_73 j p) =
        Sum.map (ixImpl j) (ixImpl j) (Sum.map (Fin.castAdd r) (Fin.castAdd r) p) := by
      rintro j (p | p) <;> simp [castAddIdentity_3]
    rw [matrixIdentity_429, coeffMembership, submatrix_apply, e, e, condIdentity_5]; cases j <;> rfl
theorem fromBlocksExacts {B : ℝ} (h0 : 0 ≤ B) {A A' : matrixSymplecticGroup (g + r) ℂ} (h : Bd B A) (h' : Bd B A') : Bd B (rootMultiplicityEqD A A') := by
  have : Bd B (fromBlocks A 0 0 A') := by
    rintro (p | p) (q | q)
    exacts [h p q, norm_zero.trans_le h0, norm_zero.trans_le h0, h' p q]
  exact fun _ _ => this _ _
theorem coreConditionSubmatrix {G G' N : ℕ} {ι : Fin G' → Fin G} (hι : Function.Injective ι) {A : matrixSymplecticGroup G ℤ} (h : CoreCondition N A 1) :
    CoreCondition N (A.submatrix (Sum.map ι ι) (Sum.map ι ι)) 1 := fun p q => by
  simpa [Matrix.one_apply, (Sum.map_injective.2 ⟨hι, hι⟩).eq_iff] using h (Sum.map ι ι p) (Sum.map ι ι q)

def matrixGt_13 {G G' : ℕ} (ι : Fin G' → Fin G) (w : submoduleInProof_9 G) : submoduleInProof_9 G' := isTranscendenceBasisEqTrdeg ((sym w).submatrix ι ι)
theorem symIdentity_12 {G : ℕ} (w : submoduleInProof_9 G) : (sym w).IsSymm := by
  ext i j
  simp only [sym, transpose_apply, of_apply]
  split_ifs with h1 h2 h2
  · obtain rfl := le_antisymm h1 h2; rfl
  · rfl
  · rfl
  · exact absurd (le_of_not_ge h1) h2
theorem symIdentity_24 {G G' : ℕ} (ι : Fin G' → Fin G) (w : submoduleInProof_9 G) : sym (matrixGt_13 ι w) = (sym w).submatrix ι ι :=
  symIdentity_2 ((symIdentity_12 w).submatrix ι)
theorem analyticAtMatrixGt {G G' : ℕ} (ι : Fin G' → Fin G) (w : submoduleInProof_9 G) : AnalyticAt ℂ (matrixGt_13 ι) w := by
  refine AnalyticAt.pi fun a => ?_
  simp only [matrixGt_13, isTranscendenceBasisEqTrdeg, sym, submatrix_apply, of_apply]
  split_ifs
  all_goals exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : SequenceOfBlowupsCondition.matrixInProof_34 G => ℂ) _).analyticAt w
theorem mapsToMatrixGt {G G' : ℕ} {ι : Fin G' → Fin G} (hι : Function.Injective ι) : Set.MapsTo (matrixGt_13 ι) (submoduleInProof_11 G) (submoduleInProof_11 G') :=
  fun w hw => by show sym _ ∈ pNeEval G'; rw [symIdentity_24]; exact submatrixMembership hι hw
theorem continuousSym {G : ℕ} : Continuous (sym : submoduleInProof_9 G → Pt G) := (submoduleInProof_100 G).continuous_of_finiteDimensional
def zMod_14 (lam : ℝ) (w : submoduleInProof_9 (g + r)) : submoduleInProof_9 (g + r) := w + isTranscendenceBasisEqTrdeg (distBound_6 g (((lam : ℂ) * I) • (1 : Pt r)))
theorem symEqLam (lam : ℝ) (w : submoduleInProof_9 (g + r)) : sym (zMod_14 lam w) = up lam (sym w) :=
  ((submoduleInProof_100 _).map_add _ _).trans (congrArg (sym w + ·) (symIdentity_2 (distBoundIsSymm (isSymmInProof_6 _))))

section
variable {G : ℕ} {d e : Type} [Fintype d] [Fintype e] {h : MvPolynomial d ℂ} {S : Set (inrIdentitySubmodule G d e)} {Γ : Subgroup (submoduleAddSubmonoid G)}
theorem famGtSym_2 (j2Impl : SequenceOfBlowupsCondition.NumberFieldIsCMCondition) (hValuationSubringGtPowerSeries : SequenceOfBlowupsCondition.IdealCondition) (sumBound : SequenceOfBlowupsCondition.MatrixIdealConditionCondition) (ht : KroneckerMapMatrixCondition) (k4 : SequenceOfBlowupsCondition.IntermediateFieldSubgroupEquiv) (mon : SequenceOfBlowupsCondition.SubmoduleCondition_7) (coreInProof_8 : SequenceOfBlowupsCondition.SubgroupLieSubalgebraCondition) (addBound_3 : LieSubmoduleCondition)
    (hc : MvPolynomialSubgroupMemZeroLocusData h S Γ) (cn : IsConnected S) (X : PderivGtCondition S Γ g) (f4 : ∀ γ : Γ, CoreCondition 4 (X.π γ).1 1) :
    FamImpl (fun _ => X.π) ((fun p _ => sym (X.pr p.2.1)) '' S) := by
  refine ⟨?_, ?_, cn.2.image _ (continuousOn_pi.2 fun _ => continuousSym.comp_continuousOn fun p a =>
    (ContinuousAt.comp (f := fun p : inrIdentitySubmodule G d e => p.2.1) (X.analyticAtGtPolynomial p a).1.continuousAt (by fun_prop)).continuousWithinAt),
    fun _ => f4, fun _ _ Λ hΛ => ?_, fun _ => ?_⟩
  · rintro _ ⟨p, a, rfl⟩ _; exact (X.analyticAtGtPolynomial p a).2
  · rintro γ _ ⟨p, a, rfl⟩
    exact ⟨_, hc.intermediateFieldAlgebraicNumbers γ γ.2 p a, funext fun _ => (congrArg sym (X.zMod_5 γ p a)).trans (arithmeticActionEqSym j2Impl _ (X.analyticAtGtPolynomial p a).2).symm⟩
  · rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
    exact stabMembership_3 sumBound ht k4 hc cn X Λ hΛ p hp q hq
  · obtain ⟨Z, z1Impl, z2Impl⟩ := rangeMembership_16 hValuationSubringGtPowerSeries mon coreInProof_8 addBound_3 hc cn X
    refine ⟨Z, z1Impl, ?_⟩
    rintro U hU _ ⟨p, hp, rfl⟩ x hx
    obtain ⟨s, c, u, v⟩ := z2Impl p hp
    refine (v x).symm.subst (motive := (· ∈ U)) (sum_mem fun γ a => Submodule.smul_mem _ _ ?_)
    obtain ⟨δ, rfl⟩ := u γ a
    exact hU δ x hx
end

theorem toCIdentity_16 {Γ : Subgroup (submoduleAddSubmonoid (g + r))} {𝔩 : Lie (g + r)} (h : ∀ A ∈ 𝔩, ∃ (n : ℕ) (c : Fin n → ℚ)
    (γ : Fin n → submoduleAddSubmonoid (g + r)), (∀ i, γ i ∈ Γ) ∧ ∀ Y, LowLieCondition Y → A * Y - Y * A = ∑ i, c i • (derivationInProof (γ i).1 * Y * derivationInProof (γ i)⁻¹.1 - Y))
    {D : matrixSymplecticGroup (g + r) ℂ} (hD : D ∈ OptimalSubvarieties.integralBound 𝔩) : ∃ (n : ℕ) (c : Fin n → ℂ) (γ : Fin n → Γ), ∀ Y, LowLieCondition Y →
      D * OptimalSubvarieties.toC Y - OptimalSubvarieties.toC Y * D = ∑ i, c i • OptimalSubvarieties.toC (derivationInProof (γ i).1.1 * Y * derivationInProof (γ i)⁻¹.1.1 - Y) := by
  let Ψ : matrixSymplecticGroup (g + r) ℂ →ₗ[ℂ] {Y : matrixSymplecticGroup (g + r) ℚ // LowLieCondition Y} → matrixSymplecticGroup (g + r) ℂ :=
    .pi fun Y => LinearMap.mulRight ℂ (OptimalSubvarieties.toC Y.1) - LinearMap.mulLeft ℂ (OptimalSubvarieties.toC Y.1)
  let φ : Γ → {Y : matrixSymplecticGroup (g + r) ℚ // LowLieCondition Y} → matrixSymplecticGroup (g + r) ℂ := fun γ Y => OptimalSubvarieties.toC (derivationInProof γ.1.1 * Y.1 * derivationInProof γ⁻¹.1.1 - Y.1)
  obtain ⟨n, c, y, e⟩ := Submodule.mem_span_set'.1 (submoduleIdentity_11 (p := .span ℂ (Set.range φ)) Ψ hD (by
    rintro _ ⟨A, hA, rfl⟩
    obtain ⟨n, c, γ, u, v⟩ := h A hA
    have : Ψ (OptimalSubvarieties.toC A) = ∑ i, (c i : ℂ) • φ ⟨γ i, u i⟩ := funext fun Y => by
      have := congrArg (Rat.castHom ℂ).mapMatrix (v Y.1 Y.2)
      rw [map_sub, map_mul, map_mul, map_sum] at this
      refine this.trans ?_
      rw [Finset.sum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      ext a b
      exact Rat.cast_mul _ _
    rw [this]
    exact sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)))
  choose γ hγ using fun i => (y i).2
  refine ⟨n, c, γ, fun Y hY => (congrFun e ⟨Y, hY⟩).symm.trans ?_⟩
  rw [Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ => by rw [← hγ i]; rfl

theorem existsArithmeticActionEqv (l2Impl : TendstoFilterCondition) (valuationEqOne_5 : AevalIdentityArithmeticAction) (G : ℕ) : ∃ C : ℝ, 1 ≤ C ∧ ∀ τ ∈ pNeEval G, ∀ τ' ∈ pNeEval G, ∀ (α α' κ : submoduleAddSubmonoid G) (B K : ℝ),
    1 ≤ K → Bd B (ofRealIdentity (arithmeticActionImpl α.1 τ)) → Bd B (ofRealIdentity (arithmeticActionImpl α'.1 τ')) → Eqv K τ' (arithmeticActionImpl κ.1 τ) → Bd (C * B * K) (α' * κ * α⁻¹).1 := by
  obtain ⟨C, hC, E⟩ := valuationEqOne_5 G
  have am : ∀ (γ : submoduleAddSubmonoid G), ∀ τ ∈ pNeEval G, arithmeticActionImpl γ.1 τ ∈ pNeEval G := fun γ τ h => by
    rw [(l2Impl G).1]; exact (((l2Impl G).2.2.2 _ ((l2Impl G).2.1 γ).1).2 τ h).1
  refine ⟨C, hC, fun τ h τ' h' α α' κ B K hK b1Impl b2Impl e p q => ?_⟩
  have := ((E _ (am α τ h)).2.2.2 _ (am α' τ' h')).1 B K (castMatrix ℝ (α' * κ * α⁻¹)) (by linarith) b1Impl b2Impl (fun x => ?_) p q
  · rw [Int.norm_eq_abs]; exact this
  have a1 := (E τ h).1 α (castMatrix ℝ α⁻¹ *ᵥ x)
  rw [mulVec_mulVec, ← castMatrixIdentity_3, mul_inv_cancel, castMatrixEqOne_3, one_mulVec] at a1
  rw [castMatrixIdentity_3, castMatrixIdentity_3, ← mulVec_mulVec, ← mulVec_mulVec, (E τ' h').1, a1]
  have a2 : aevalIdentity_28 τ' _ ≤ K * aevalIdentity_28 (arithmeticActionImpl κ.1 τ) _ := (e (castMatrix ℝ κ *ᵥ castMatrix ℝ α⁻¹ *ᵥ x)).2
  rw [(E τ h).1] at a2
  exact a2.trans (mul_le_mul_of_nonneg_right (by nlinarith) (aevalIdentityNonneg τ h _))

end OptimalSubvarieties.ThetaGaloisOrbits
