import P.MumfordTateHeights.EffectiveLieBounds.MkIff
import P.SiegelThetaBounds.ThetaCharacteristics.HfImageCongr
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.EffectiveLieBounds
open Matrix Complex SiegelModularVarieties NumberField
open OptimalSubvarieties.ThetaGaloisOrbits (snocLast sInfAlg AlgImpl rtImpl IsSymmSubCondition LieTCondition SubValuationSubringCondition ArtinLSeriesCarrier SubNumberFieldCondition NumberFieldSubCondition submoduleField subInProof_28 ht submoduleInProof_3 NotInPrimeSubalgebraCondition IsAlgebraicValuationCondition MvPolynomialAevalCondition SubNumberFieldCondition_2 kroneckerMapTraceEnd ValuationCondition_3 DimFinrankCondition PrimrecConstCondition idealSpan_2)
open OptimalSubvarieties.ThetaValueBounds (SubmoduleMatrixCondition valuationLePow Ext PolynomialMonicCondition OnePointCenterInvariantCondition SubmoduleSubmonoidMatrixCondition NumberFieldFiniteDimensional MatrixSubmoduleMatrixCondition)
open OptimalSubvarieties.ThetaGaloisOrbits.G (matrixInProof_23 submoduleMatrixMembership vMembership_3 submoduleMatrixIff aMemU submoduleMatrixMembership_2 lieInProof_8 wMembership normalizerIffMul_2 ddImpl atTopElim pp ConeCondition)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g g₀ g₁ r : ℕ}

section
variable {R : Type} [CommRing R]
def reindexFromBlocks_2 (c : R) (v : OptimalSubvarieties.subringInProof_9 g r R) (S : subalgebraInProof_3 r R) : matrixSymplecticGroup (g + r) R := reindex (e3Impl g r) (e3Impl g r)
  (fromBlocks 0 (fromCols 0 v) (fromRows (-(vᵀ * J (Fin g) R)) 0) (fromBlocks (-c • 1) S 0 (c • 1)))
def subalgebraInProof_113 (p q : OptimalSubvarieties.subringInProof_9 g r R) : subalgebraInProof_3 r R := qᵀ * J (Fin g) R * p - pᵀ * J (Fin g) R * q
def submoduleZMod_9 (A : matrixSymplecticGroup (g + r) R) : OptimalSubvarieties.subringInProof_9 g r R := A.submatrix (e3Impl g r ∘ .inl) (e3Impl g r ∘ .inr ∘ .inr)
def placeValuationIdentity (A : matrixSymplecticGroup (g + r) R) : subalgebraInProof_3 r R := A.submatrix (e3Impl g r ∘ .inr ∘ .inl) (e3Impl g r ∘ .inr ∘ .inr)
def matrixInProof_44 (P : Matrix (idealMvPowerSeries_2 g × Fin r) (idealMvPowerSeries_2 g × Fin r) R) : OptimalSubvarieties.subringInProof_9 g r R →ₗ[R] OptimalSubvarieties.subringInProof_9 g r R where
  toFun w := of fun i j => (P *ᵥ comapIffValuation_3 w) (i, j)
  map_add' a b := Matrix.ext fun i j => congrFun (mulVec_add P (comapIffValuation_3 a) (comapIffValuation_3 b)) (i, j)
  map_smul' c a := Matrix.ext fun i j => congrFun (mulVec_smul P c (comapIffValuation_3 a)) (i, j)
theorem matrixIdentity_152 (P Q : Matrix (idealMvPowerSeries_2 g × Fin r) (idealMvPowerSeries_2 g × Fin r) R) (w : OptimalSubvarieties.subringInProof_9 g r R) : matrixInProof_44 (P * Q) w = matrixInProof_44 P (matrixInProof_44 Q w) :=
  Matrix.ext fun i j => congrFun (mulVec_mulVec (comapIffValuation_3 w) P Q).symm (i, j)
theorem matrixIdentity_71 (c : R) (P : Matrix (idealMvPowerSeries_2 g × Fin r) (idealMvPowerSeries_2 g × Fin r) R) (w : OptimalSubvarieties.subringInProof_9 g r R) : matrixInProof_44 (c • P) w = c • matrixInProof_44 P w :=
  Matrix.ext fun i j => congrFun (smul_mulVec c P (comapIffValuation_3 w)) (i, j)
theorem matrixEqMul_14 (u : matrixSymplecticGroup g R) (w : OptimalSubvarieties.subringInProof_9 g r R) : matrixInProof_44 (valuationLePow (Fin r) u) w = u * w := by
  ext i j
  simp [-Fintype.sum_sum_type, matrixInProof_44, valuationLePow, mulVec, dotProduct, comapIffValuation_3, blockDiagonal_apply, Fintype.sum_prod_type, mul_apply]
variable {S : Type} [CommRing S] (f : R →+* S)
theorem matrixIdentity_157 (P : Matrix (idealMvPowerSeries_2 g × Fin r) (idealMvPowerSeries_2 g × Fin r) R) (w : OptimalSubvarieties.subringInProof_9 g r R) : (matrixInProof_44 P w).map f = matrixInProof_44 (P.map f) (w.map f) :=
  Matrix.ext fun i j => RingHom.map_mulVec f P (comapIffValuation_3 w) (i, j)
theorem subalgebraIdentity_22 (p q : OptimalSubvarieties.subringInProof_9 g r R) : (subalgebraInProof_113 p q).map f = subalgebraInProof_113 (p.map f) (q.map f) := by
  rw [subalgebraInProof_113, Matrix.map_sub _ (map_sub f), Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, map_J]; rfl
theorem traceIdentity_8 (χ X : subalgebraInProof_3 r R) : f (χ * X).trace = (χ.map f * X.map f).trace := by
  simp [trace, mul_apply]
theorem smulIdentity_8 {m n : Type} (c : R) (X : Matrix m n R) : (c • X).map f = f c • X.map f := by ext; simp
theorem surjectiveMapApplyEq_2 (c : R) (v : OptimalSubvarieties.subringInProof_9 g r R) (X : subalgebraInProof_3 r R) : (reindexFromBlocks_2 c v X).map f = reindexFromBlocks_2 (f c) (v.map f) (X.map f) := by
  ext x y
  obtain ⟨x, rfl⟩ := (e3Impl g r).surjective x
  obtain ⟨y, rfl⟩ := (e3Impl g r).surjective y
  simp only [reindexFromBlocks_2, map_apply, reindex_apply, submatrix_apply, Equiv.symm_apply_apply]
  rcases x with x | x | x <;> rcases y with (y | y) | y | y <;> simp [one_apply, apply_ite f, J, mul_apply]
theorem subalgebraIdentity_13 {u : matrixSymplecticGroup g R} {k : R} (h : uᵀ * J (Fin g) R * u = k • J (Fin g) R) (p q : OptimalSubvarieties.subringInProof_9 g r R) :
    subalgebraInProof_113 (u * p) (u * q) = k • subalgebraInProof_113 p q := by
  have : ∀ p q : OptimalSubvarieties.subringInProof_9 g r R, (u * q)ᵀ * J (Fin g) R * (u * p) = k • (qᵀ * J (Fin g) R * p) := fun p q => by
    rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← h]; simp only [transpose_mul, Matrix.mul_assoc]
  rw [subalgebraInProof_113, this, this, subalgebraInProof_113, smul_sub]

theorem continuousAtGt {u u' : matrixSymplecticGroup (g + r) R} {k : R} (i : u' * u = 1)
    (row : ∀ j, u (.inr (Fin.natAdd g j)) = Pi.single (.inr (Fin.natAdd g j)) 1)
    (m : uᵀ * J (Fin (g + r)) R * u = k • J (Fin (g + r)) R) : (coeffMembership u)ᵀ * J (Fin g) R * coeffMembership u = k • J (Fin g) R ∧
      (∃ u₁, coeffMembership u * u₁ = 1) ∧ ∀ A c v X, u' * reindexFromBlocks_2 c v X = A * u' →
        v - c • submoduleZMod_9 u = coeffMembership u * submoduleZMod_9 A ∧ X + subalgebraInProof_113 v (submoduleZMod_9 u) - c • (placeValuationIdentity u + (placeValuationIdentity u)ᵀ) = k • placeValuationIdentity A := by
  have i' := mul_eq_one_comm.1 i
  obtain ⟨n, hRangeEqZMod⟩ : ∃ n, u.submatrix (e3Impl g r) (e3Impl g r ∘ .inl) = fromRows (coeffMembership u) (fromRows n 0) :=
    ⟨u.submatrix (e3Impl g r ∘ .inr ∘ .inl) (e3Impl g r ∘ .inl), by
      ext ((x | x) | x | x) (y | y) <;> try rfl
      all_goals exact (congrFun (row x) _).trans (Pi.single_eq_of_ne (by simp [e3Impl, castAddNeNatAdd]) _)⟩
  have u0 : u.submatrix (e3Impl g r) (e3Impl g r ∘ .inr ∘ .inr) = fromRows (submoduleZMod_9 u) (fromRows (placeValuationIdentity u) 1) := by
    ext (x | x | x) y <;> try rfl
    exact (congrFun (row x) _).trans (by simp [e3Impl, Pi.single_apply, one_apply, eq_comm])
  have j : (J (Fin (g + r)) R).submatrix (e3Impl g r) (e3Impl g r) = fromBlocks (J (Fin g) R) 0 0 (fromBlocks 0 (-1) 1 0) := by
    ext ((x | x) | x | x) ((y | y) | y | y) <;> simp [e3Impl, J, one_apply, castAddNeNatAdd, fun a b => (castAddNeNatAdd (g₀ := g) (g₁ := r) a b).symm]
  have constantCoeffEqAdd : ∀ {p q : Type} (a : p → idealMvPowerSeries_2 g ⊕ Fin r ⊕ Fin r) (b : q → idealMvPowerSeries_2 g ⊕ Fin r ⊕ Fin r) (A' A : matrixSymplecticGroup (g + r) R),
      A' * u = u * A → (u.submatrix (e3Impl g r) (e3Impl g r ∘ a))ᵀ * ((J (Fin (g + r)) R).submatrix (e3Impl g r) (e3Impl g r) *
        (A'.submatrix (e3Impl g r) (e3Impl g r) * u.submatrix (e3Impl g r) (e3Impl g r ∘ b))) =
      k • ((J (Fin (g + r)) R).submatrix (e3Impl g r) (e3Impl g r) * A.submatrix (e3Impl g r) (e3Impl g r ∘ b)).submatrix a id :=
    fun a b A' A e => by
      rw [submatrix_mul_equiv A' u _ (e3Impl g r), submatrix_mul_equiv (J _ R) _ _ (e3Impl g r),
        submatrix_mul_equiv (J _ R) A _ (e3Impl g r), transpose_submatrix, submatrix_mul_equiv uᵀ _ _ (e3Impl g r), e,
        ← mul_assoc, ← mul_assoc, m, smul_mul_assoc]
      rfl
  rw [j] at constantCoeffEqAdd
  have c0 : ∀ A : matrixSymplecticGroup (g + r) R, ∃ x, A.submatrix (e3Impl g r) (e3Impl g r ∘ .inr ∘ .inr) = fromRows (submoduleZMod_9 A) (fromRows (placeValuationIdentity A) x) :=
    fun A => ⟨A.submatrix (e3Impl g r ∘ .inr ∘ .inr) (e3Impl g r ∘ .inr ∘ .inr), by ext (x | x | x) y <;> rfl⟩
  have s1 : ∀ {q : Type} (a : Matrix (idealMvPowerSeries_2 g) q R) (b : Matrix (Fin r ⊕ Fin r) q R), (fromRows a b).submatrix .inl id = a :=
    fun _ _ => rfl
  have s2 : ∀ {q : Type} (a : Matrix (idealMvPowerSeries_2 g) q R) (b c : Matrix (Fin r) q R),
    (fromRows a (fromRows b c)).submatrix (.inr ∘ .inr) id = c := fun _ _ _ => rfl
  have h1 := constantCoeffEqAdd .inl .inl 1 1 (by simp)
  have h2 := constantCoeffEqAdd .inl (.inr ∘ .inr) 1 1 (by simp)
  rw [hRangeEqZMod, submatrix_one_equiv, show (1 : matrixSymplecticGroup (g + r) R).submatrix (e3Impl g r) (e3Impl g r ∘ .inl) = fromRows 1 0 by
    ext (x | x) y <;> simp [one_apply]] at h1
  rw [hRangeEqZMod, u0, submatrix_one_equiv, show (1 : matrixSymplecticGroup (g + r) R).submatrix (e3Impl g r) (e3Impl g r ∘ .inr ∘ .inr) =
    fromRows 0 (fromRows 0 1) by ext (x | x | x) y <;> simp [one_apply]] at h2
  simp only [fromBlocks_mul_fromRows, s1, transpose_fromRows, fromCols_mul_fromRows, Matrix.one_mul, Matrix.mul_one,
    Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, transpose_zero, smul_zero, Matrix.mul_neg,
    ← Matrix.mul_assoc] at h1 h2
  obtain ⟨k', hk⟩ : ∃ k' : R, coeffMembership u * (k' • (-J (Fin g) R * ((coeffMembership u)ᵀ * J (Fin g) R))) = 1 := by
    rcases isEmpty_or_nonempty (idealMvPowerSeries_2 g) with _ | ⟨⟨x⟩⟩
    · exact ⟨0, Subsingleton.elim _ _⟩
    have a : k • (J (Fin (g + r)) R * (u' * (-J (Fin (g + r)) R * u'ᵀ))) = 1 := by
      rw [← smul_mul_assoc, ← m, mul_assoc, ← mul_assoc u, i', one_mul, mul_assoc, ← mul_assoc (J _ R), mul_neg, J_squared,
        neg_neg, one_mul, ← transpose_mul, i, transpose_one]
    have b := congrFun (congrFun a (e3Impl g r (.inl x))) (e3Impl g r (.inl x))
    rw [Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_comm] at b
    exact ⟨_, mul_eq_one_comm.1 (by
      rw [smul_mul_assoc, mul_assoc, h1, mul_smul_comm, smul_smul, b, one_smul, neg_mul, J_squared, neg_neg])⟩
  refine ⟨h1, ⟨_, hk⟩, fun A c v X e => ?_⟩
  have e' : reindexFromBlocks_2 c v X * u = u * A := by
    rw [← one_mul (reindexFromBlocks_2 c v X), ← i', mul_assoc u, e, mul_assoc, mul_assoc, i, mul_one]
  have h3 := constantCoeffEqAdd .inl (.inr ∘ .inr) _ _ e'
  have h4 := constantCoeffEqAdd (.inr ∘ .inr) (.inr ∘ .inr) _ _ e'
  obtain ⟨x, hx⟩ := c0 A
  rw [u0, hx, reindexFromBlocks_2, reindex_apply, submatrix_submatrix, Equiv.symm_comp_self, submatrix_id_id] at h3 h4
  rw [hRangeEqZMod] at h3
  have fa : ∀ a b c d : subalgebraInProof_3 r R, fromRows a b + fromRows c d = fromRows (a + c) (b + d) := fun _ _ _ _ => by
    ext (x | x) y <;> rfl
  simp only [fromBlocks_mul_fromRows, s1, s2, transpose_fromRows, fromCols_mul_fromRows, Matrix.one_mul, Matrix.mul_one,
    Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, transpose_zero, Matrix.mul_neg, Matrix.neg_mul, fromRows_mul, fa,
    transpose_one, Matrix.mul_smul, Matrix.smul_mul, neg_smul, ← Matrix.mul_assoc] at h3 h4
  refine ⟨sub_eq_zero.1 ?_, by clear * - h4; rw [← h4, subalgebraInProof_113, smul_add]; module⟩
  clear * - h1 h2 h3 hk
  have z : (coeffMembership u)ᵀ * J (Fin g) R * (v - c • submoduleZMod_9 u - coeffMembership u * submoduleZMod_9 A) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_smul, ← Matrix.mul_assoc, h1, Matrix.smul_mul, ← h3,
      eq_of_sub_eq_zero ((sub_eq_add_neg _ _).trans h2)]
    module
  rw [← Matrix.one_mul (_ - _), ← hk, Matrix.mul_assoc, Matrix.smul_mul, Matrix.mul_assoc, z]
  simp
end

theorem xEqZero_22 {x : ℚ} (h : ∀ N : ℕ, 0 < N → ∃ z : ℤ, x = N * z) : x = 0 := by
  obtain ⟨a, rfl⟩ := h 1 one_pos
  obtain ⟨z, e⟩ := h (a.natAbs + 1) (Nat.succ_pos _)
  have : a = ((a.natAbs + 1 : ℕ) : ℤ) * z := by
    rw [Nat.cast_one, one_mul] at e
    exact Int.cast_injective (α := ℚ) (by rw [Int.cast_mul, Int.cast_natCast, ← e])
  simp [Int.eq_zero_of_dvd_of_natAbs_lt_natAbs ⟨z, this⟩ (by omega)]
theorem matrixIff_8 {D : ℕ} {P : Matrix (idealMvPowerSeries_2 g × Fin r) (idealMvPowerSeries_2 g × Fin r) ℤ} {w : OptimalSubvarieties.subringInProof_9 g r ℚ} :
    subgroupRingAut D P w ↔ matrixInProof_44 (P.map (Int.castRingHom ℚ)) w = (D : ℚ) • w :=
  ⟨fun h => Matrix.ext fun i j => congrFun h (i, j), fun h => funext fun p => congrFun (congrFun h p.1) p.2⟩
theorem matrixCastRingHom {D : ℕ} {P : Matrix (idealMvPowerSeries_2 g × Fin r) (idealMvPowerSeries_2 g × Fin r) ℤ} (h : P * P = (D : ℤ) • P) (w : OptimalSubvarieties.subringInProof_9 g r ℚ) :
    subgroupRingAut D P (matrixInProof_44 (P.map (Int.castRingHom ℚ)) w) := matrixIff_8.2 (by
  rw [← matrixIdentity_152, ← Matrix.map_mul, h, smulIdentity_8, matrixIdentity_71, map_natCast])
theorem lift {m n : Type} (N : ℕ) (x : Matrix m n (ZMod N)) : ∃ y : Matrix m n ℤ, y.map (Int.castRingHom (ZMod N)) = x := by
  choose y h using fun i j => ZMod.intCast_surjective (x i j)
  exact ⟨of y, Matrix.ext h⟩
theorem lieEqSubDep (E : Ext) (T : Pt (g + r)) : lieInProof_2 ⊥ T ≤ OptimalSubvarieties.subDep T := sup_le le_rfl fun A h => by
  obtain ⟨S, y, rfl⟩ := (isUnitIff E).1 h
  rw [(Submodule.mem_bot ℚ).1 y, subringEqZero E.matrixIdentity_5.1]
  exact zero_mem _

theorem traceDivisibility_2 (E : Ext) {σ : ℂ ≃+* ℂ} {T T' : Pt (g + r)} {u} (mm : SrcTgtPureClsData σ T T' u) {𝔨 B L} (t : ConstVarSaturationData 𝔨 B L)
    (ad : OptimalSubvarieties.IntegralIdentityLogCondition (mk true 𝔨 B L) T) {D : ℕ} {P P' : Matrix (idealMvPowerSeries_2 g × Fin r) (idealMvPowerSeries_2 g × Fin r) ℤ} (pp : P * P = (D : ℤ) • P)
    (hB : ∀ w, w ∈ B ↔ subgroupRingAut D P w) (hP : ∀ N : ℕ, 0 < N → GaloisOrbitLemmas.Dv N (valuationLePow (Fin r) (coeffMembership (u N)) * P - P' * valuationLePow (Fin r) (coeffMembership (u N))))
    (N : ℕ) (inlInr_2 : 0 < N) : (∀ χ : subalgebraInProof_3 r ℤ, (∀ S ∈ L, (χ.map (Int.cast : ℤ → ℚ) * S).trace = 0) → ∀ x y,
      (N : ℤ) ∣ (χ * subalgebraInProof_113 (matrixInProof_44 P' x) (matrixInProof_44 P' y)).trace) ∧ ∃ b n, ∀ c v X, derivationInProof (reindexFromBlocks_2 c v X) ∈ lieInProof_2 ⊥ T' →
      GaloisOrbitLemmas.Dv N ((D : ℤ) • (v - c • b) - matrixInProof_44 P' (v - c • b)) ∧ ∀ χ : subalgebraInProof_3 r ℤ,
        (∀ S ∈ L, (χ.map (Int.cast : ℤ → ℚ) * S).trace = 0) → (N : ℤ) ∣ (χ * (X + subalgebraInProof_113 v b - c • n)).trace := by
  obtain ⟨u', instValuationSubringInstHMul, valuationEqOne_8⟩ := ((E.overSpec.2.1 g r).1 σ T T' u mm).1
  obtain ⟨k, -, hk⟩ := mm.mul N inlInr_2
  let φ := Int.castRingHom (ZMod N)
  have natDegreeBound : ∀ z : ℤ, (N : ℤ) ∣ z ↔ φ z = 0 := fun z => (ZMod.intCast_zmod_eq_zero_iff_dvd z N).symm
  obtain ⟨h1, ⟨u₁, h2⟩, h3⟩ := continuousAtGt (u := (u N).map φ) (u' := (u' N).map φ) (k := φ k)
    (by
      have : (_ : matrixSymplecticGroup _ ℤ).map φ = (_ : matrixSymplecticGroup _ ℤ).map φ := colIdentityMemValuationSubring.matrixIff.1 (valuationEqOne_8 N inlInr_2)
      rwa [Matrix.map_mul, Matrix.map_one _ (map_zero φ) (map_one φ)] at this)
    (fun j => funext fun x => by simp [mm.row, Pi.single_apply]) (by
      have : (_ : matrixSymplecticGroup _ ℤ).map φ = (_ : matrixSymplecticGroup _ ℤ).map φ := colIdentityMemValuationSubring.matrixIff.1 hk
      rwa [Matrix.map_mul, Matrix.map_mul, smulIdentity_8, map_J] at this)
  have cm : ∀ w, matrixInProof_44 (P'.map φ) (coeffMembership ((u N).map φ) * w) = coeffMembership ((u N).map φ) * matrixInProof_44 (P.map φ) w := fun w => by
    have : (valuationLePow (Fin r) (coeffMembership (u N)) * P).map φ = (P' * valuationLePow (Fin r) (coeffMembership (u N))).map φ := Matrix.ext fun i j =>
      sub_eq_zero.1 ((map_sub φ _ _).symm.trans ((natDegreeBound _).1 (hP N inlInr_2 i j)))
    rw [Matrix.map_mul, Matrix.map_mul, valuationLePow, blockDiagonal_map _ _ (map_zero φ)] at this
    rw [← matrixEqMul_14, ← matrixEqMul_14, ← matrixIdentity_152, ← matrixIdentity_152]
    exact congrArg (matrixInProof_44 · w) this.symm
  have zzImpl : ∀ χ X : subalgebraInProof_3 r ℤ, (∀ S ∈ L, (χ.map (Int.cast : ℤ → ℚ) * S).trace = 0) → X.map (Int.castRingHom ℚ) ∈ L →
      (χ.map φ * (φ k • X.map φ)).trace = 0 := fun χ X h x => by
    rw [Matrix.mul_smul, trace_smul, ← traceIdentity_8, show (χ * X).trace = 0 from
      (Int.cast_eq_zero (α := ℚ) (n := (χ * X).trace)).1 ((traceIdentity_8 (Int.castRingHom ℚ) χ X).trans (h _ x)),
      map_zero, smul_zero]
  refine ⟨fun χ h x y => (natDegreeBound _).2 ?_, submoduleZMod_9 (u N), placeValuationIdentity (u N) + (placeValuationIdentity (u N))ᵀ, fun c v X h => ?_⟩
  · obtain ⟨x', ex⟩ := lift N (u₁ * x.map φ)
    obtain ⟨y', eyImpl⟩ := lift N (u₁ * y.map φ)
    rw [traceIdentity_8, subalgebraIdentity_22, matrixIdentity_157, matrixIdentity_157, ← Matrix.one_mul (x.map φ), ← Matrix.one_mul (y.map φ), ← h2, Matrix.mul_assoc,
      Matrix.mul_assoc, ← ex, ← eyImpl, cm, cm, subalgebraIdentity_13 h1, ← matrixIdentity_157, ← matrixIdentity_157, ← subalgebraIdentity_22]
    refine zzImpl χ _ h ?_
    rw [subalgebraIdentity_22, matrixIdentity_157, matrixIdentity_157]
    exact t.2.2.2 _ ((hB _).2 (matrixCastRingHom pp _)) _ ((hB _).2 (matrixCastRingHom pp _))
  obtain ⟨A, ⟨hA, -⟩, e⟩ := (E.overSpec.2.2 g r _ _ _ _ ⊥ instValuationSubringInstHMul fun S h => (Submodule.mem_bot ℚ).1 h ▸ isSymm_zero).2 N inlInr_2
    (reindexFromBlocks_2 c v X) ⟨h, by
      rw [show derivationInProof (reindexFromBlocks_2 c v X) = analyticAtIdentity _ 0 _ _ from surjectiveMapApplyEq_2 (Int.castRingHom ℚ) c v X,
        ((E.matrixIdentity_5.1 g r).1 ℚ _ 0 0 0 0 _ 0 _ 0).2.2.1]
      exact zero_mem _⟩
  obtain ⟨c', -, a, -, w, hw, S, hS, eA⟩ := (mk_iff E t).1
    (((E.matrixIdentity_5.2.2.2.2.1 g r).2.2 T mm.src).2.1 _ ad.2.2 (lieEqSubDep E T hA))
  have e1 : (submoduleZMod_9 A).map (Int.castRingHom ℚ) = w := (congrArg submoduleZMod_9 eA).trans (Matrix.ext fun _ _ => fromBlocksIdentity_4 ..)
  have e2 : (placeValuationIdentity A).map (Int.castRingHom ℚ) = S := (congrArg placeValuationIdentity eA).trans (Matrix.ext fun _ _ => fromBlocksIdentity_4 ..)
  have e3Impl : matrixInProof_44 P (submoduleZMod_9 A) = (D : ℤ) • submoduleZMod_9 A := Matrix.map_injective (f := Int.castRingHom ℚ) Int.cast_injective (by
    beta_reduce
    rw [matrixIdentity_157, smulIdentity_8, e1, map_natCast]; exact matrixIff_8.1 ((hB w).1 hw))
  obtain ⟨r1, r2⟩ := h3 (A.map φ) (φ c) (v.map φ) (X.map φ) (by
    have : (_ : matrixSymplecticGroup _ ℤ).map φ = (_ : matrixSymplecticGroup _ ℤ).map φ := colIdentityMemValuationSubring.matrixIff.1 e
    rwa [Matrix.map_mul, Matrix.map_mul, surjectiveMapApplyEq_2] at this)
  have addBound : (v - c • submoduleZMod_9 (u N)).map φ = coeffMembership ((u N).map φ) * (submoduleZMod_9 A).map φ := by
    rw [Matrix.map_sub _ (map_sub φ), smulIdentity_8]; exact r1
  refine ⟨fun i j => (natDegreeBound _).2 (congrFun (congrFun (show Matrix.map _ φ = 0 from ?_) i) j), fun χ h => (natDegreeBound _).2 ?_⟩
  · rw [Matrix.map_sub _ (map_sub φ), smulIdentity_8, matrixIdentity_157, addBound, cm, ← matrixIdentity_157, e3Impl, smulIdentity_8, Matrix.mul_smul, sub_self]
  · rw [traceIdentity_8, Matrix.map_sub _ (map_sub φ), Matrix.map_add _ (map_add φ), smulIdentity_8, subalgebraIdentity_22,
      Matrix.map_add _ (map_add φ)]
    exact (congrArg (fun x => (χ.map φ * x).trace) r2).trans (zzImpl χ _ h (e2 ▸ hS))
end OptimalSubvarieties.EffectiveLieBounds
