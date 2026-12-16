import P.PadicFrobeniusMethod.FrobeniusDeformations.StatementEqProofType
import P.PadicFrobeniusMethod.FrobeniusDeformations.RelativeInequalityAt

set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicFrobenius.X
open Matrix Dt K FrobeniusMatrices MvPolynomial
open matrixInProof_3 (DenEqvCondition algebraicIndependentEqZero idealEqFinrank EtaleCoordinates Over)
variable {D : Dt} {𝒞 : D.BaseBaseIsAlgebraicYData} {p : ℕ} [Fact p.Prime] {e : padicAlgCl D 𝒞 p} {L L' N d : ℕ} {a a' : EtaleCoordinates e.w 𝒞 e.s L}
  {b b' : EtaleCoordinates e.w 𝒞 e.s L'} {κ κ' : FlipCondition D.n (expAevalIdentity p)} {A B : Type} [CommRing A] [CommRing B] {j : e.W →+* A} {x : a.R →+* A}
  {x' : a'.R →+* A} {Γ : FlipCondition e.s.N A} {η : b.R →+* a.R} {η' : b'.R →+* a'.R} {g : GL (Fin e.s.N) a.R} {g' : GL (Fin e.s.N) a'.R}
  {α α' : FlipCondition D.n ℚ}
theorem unfoldSearchProcedureGt (β : A →+* B) (f) : val e a a' (β.comp j) (β.comp x) (β.comp x') (Γ.map β) f = β (val e a a' j x x' Γ f) := by
  rw [val, val, eval₂_comp_left]
  congr 1; ext i; rcases i with i | i | i <;> rfl
theorem bindEqAlgebraMap_2 (β : A →+* B) (h : HsInProof e N a a' κ j x x' Γ) : HsInProof e N a a' κ (β.comp j) (β.comp x) (β.comp x') (Γ.map β) :=
  fun f t => by rw [unfoldSearchProcedureGt, h f t, map_zero]
theorem mapZeroMapPow (β : A →+* B) (i : Function.Injective β) (h : HsInProof e N a a' κ (β.comp j) (β.comp x) (β.comp x') (Γ.map β)) :
    HsInProof e N a a' κ j x x' Γ := fun f t => i (by rw [← unfoldSearchProcedureGt, h f t, map_zero])
theorem algebraMapEqCastRingHom (β : A →+* B) (h : matrixPowerSeries e N a a' κ j x x' Γ) : matrixPowerSeries e N a a' κ (β.comp j) (β.comp x) (β.comp x') (Γ.map β) :=
  fun i f t => by simpa only [unfoldSearchProcedureGt, map_pow, map_natCast] using map_dvd β (h i f t)
omit [Fact p.Prime] in
theorem powDvdA {β : A →+* B} (s : IsSaturatedImpl p β) (r : IsRegular (p : B)) (i : ℕ) : ∀ v, (p : B) ^ i ∣ β v → (p : A) ^ i ∣ v := by
  induction i with
  | zero => simp
  | succ i h =>
    rintro v ⟨w, t⟩
    obtain ⟨u, rfl⟩ := s v ⟨_, by rw [t, pow_succ', mul_assoc]⟩
    rw [map_mul, map_natCast, pow_succ', mul_assoc] at t
    exact pow_succ' (p : A) i ▸ mul_dvd_mul_left _ (h u ⟨w, r.left t⟩)
omit [Fact p.Prime] in
theorem vEqZero_14 (P : IsRegularIsAdicCompleteCondition p A) {v : A} (h : ∀ i, (p : A) ^ i ∣ v) : v = 0 := P.2.toIsHausdorff.haus v fun i => by
  rw [SModEq.zero, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton]; exact h i
theorem dvdZeroMatrixIff (P : IsRegularIsAdicCompleteCondition p A) (h : matrixPowerSeries e N a a' κ j x x' Γ) : HsInProof e N a a' κ j x x' Γ := fun f t =>
  vEqZero_14 P fun i => h i f fun _ _ _ _ _ _ u => t _ _ _ _ _ u ▸ dvd_zero _
theorem matrixIffEval_2 (h : HsInProof e N a a' κ j x x' Γ) : AddSubgroupMonoEqZeroOfNegEqZeroOf e.H e.μ Γ := (matrixIff_15 e.tosubmoduleInProof_7).1 fun i i' l =>
  (eval₂_X _ _ (Sum.inr (Sum.inr (i, i')))).symm.trans (h _ fun _ _ _ _ _ ⟨k, _, _, _, o, o', t⟩ => (eval₂_X _ _ _).trans
    (Subtype.ext (matrixInProof_416 e.tosubmoduleInProof_7 (a.fr _ _ _ o).2.1 (a'.fr _ _ _ o').2.1 k.2.1 t i i' l)))
theorem matrixInProof_333 (c : SubfieldCoprimeCondition L κ κ') (h : matrixPowerSeries e N a a' κ j x x' Γ) : matrixPowerSeries e N a a' κ' j x x' Γ := fun i f t =>
  h i f fun _ _ _ _ _ o u => t _ _ _ _ _ o ⟨u.1, normIff_2.2 fun q => (normIff_2.1 u.2.1 q).trans (normIff_2.1 c q), u.2.2⟩
theorem valueNeZero_46 (n : ¬ (p : A) ∣ 1) (h : matrixPowerSeries e N a a' κ j x x' Γ) : ∃ α, DenEqvCondition D D (p ^ (2 * N)) α ∧ SubfieldCoprimeCondition L (matrixInProof_10 p α) κ :=
  by_contra fun z => n (by simpa [val] using h 1 1 fun α _ _ _ _ _ u => (z ⟨α, u.1, u.2.1⟩).elim)
theorem expSymIff_2 (l : L' * d ^ 2 ∣ L) (h : DenEqvCondition D D d α) (h' : DenEqvCondition D D d α') {u v : FlipCondition D.n (expAevalIdentity p)} (c : SubfieldCoprimeCondition L u v) :
    SubfieldCoprimeCondition L' (matrixInProof_10 p α' * u * matrixInProof_10 p α⁻¹) (matrixInProof_10 p α' * v * matrixInProof_10 p α⁻¹) := normIff_2.2 fun q => by
  have := valuePos_20 q h.1
  rw [← sub_mul, ← mul_sub]
  refine (((matrixInProof_229 h').mul ((normIff_2.1 c q).mono (oneDivisibility q l)) (by positivity) (by positivity)).mul (matrixInProof_229 (addIff h))
    (by positivity) (by positivity)).mono (le_of_eq ?_)
  rw [Nat.cast_mul, Nat.cast_pow, norm_mul, norm_pow]; field_simp
variable (h3 : 3 < p) (m : κ ∈ existsSingle D p 3) (m' : κ' ∈ existsSingle D p 3) (c : d.Coprime p) (l : L' * d ^ 2 ∣ L) (expLeNorm : 3 ∣ L') (h : DenEqvCondition D D d α)
  (h' : DenEqvCondition D D d α') (o : Over a b η g α) (o' : Over a' b' η' g' α') (t : κ' * matrixInProof_10 p α = matrixInProof_10 p α' * κ)
include h3 m m' c l expLeNorm h h' o o' t
theorem matrixInProof_339 {β y ξ finiteIndexInProof Γ} (u : ConstVarSaturationData e N a a' κ β y ξ finiteIndexInProof Γ) :
    ConstVarSaturationData e N b b' κ' (α' * β * α⁻¹) (algebraicIndependentEqZero α y) (ξ.comp η) (finiteIndexInProof.comp η') (g'.1.map finiteIndexInProof * Γ * g⁻¹.1.map ξ) := by
  obtain ⟨k, cg, E, E', w, w', u⟩ := u
  have expLeNorm := expLeNorm.trans ((dvd_mul_right _ _).trans l)
  obtain ⟨F, z, s⟩ := subringEqSubtype h3 expLeNorm o w
  obtain ⟨F', z', s'⟩ := subringEqSubtype h3 expLeNorm o' w'
  have t1 : matrixInProof_10 p α' * κ * matrixInProof_10 p α⁻¹ = κ' := by rw [← t, mul_assoc, matrixEqOne_13 h, mul_one]
  have c1 := expSymIff_2 l h h' cg
  have c2 := expSymIff_2 l h' h (normIff_2.2 fun q => onePosOneMul (normIff_2.1 cg q) (norm_nonneg _) (matrixEqOne_8 k) (mulEqOne_4 h3 m.1)
    ((matrixInProof_229 (addIff k)).mono (by rw [Nat.cast_pow, norm_pow, valuationIdentity_7 mvPolynomialIsHomogeneous, one_pow, inv_one])) (iffSubZeroCastOne.1 m.2.2 q))
  have t2 : matrixInProof_10 p α * κ⁻¹ * matrixInProof_10 p α'⁻¹ = κ'⁻¹ := by
    rw [← t1, Matrix.mul_inv_rev, Matrix.mul_inv_rev, matrixIdentity_45 h', inv_eq_left_inv (matrixEqOne_13 h), mul_assoc]
  rw [t1, ← matrixIdentity_17, ← matrixIdentity_17] at c1
  rw [t2, ← matrixIdentity_17, ← matrixIdentity_17] at c2
  refine ⟨existsCoprime (mul_right_comm d _ d ▸ mulApplyOfRealAdd (mulApplyOfRealAdd h' k) (addIff h)) (c.mul_left c)
    (fun q => (normIff_2.1 c1 q).subAddCancelMono (normLeHouse q _) (existsSingleNormNonneg m')) fun q => ?_, c1, F, F', z, ?_, ?_⟩
  · rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, inv_eq_left_inv (mulEqOne_3 h), ← mul_assoc]
    exact (normIff_2.1 c2 q).subAddCancelMono (normLeHouse q _) (iffSubZeroCastOne.1 m'.2.2 q)
  · rwa [mulIdentity_6, yIdentity_18 h, mulIdentity_6]
  · refine eIdentity_10 h ?_
    rw [Matrix.mul_assoc _ F, s, ← Matrix.mul_assoc _ _ E, ← Matrix.map_mul, mul_assoc (_ * Γ), mulEqOne_18, mul_one, Matrix.map_mul,
      Matrix.mul_assoc _ _ E, ← u, Matrix.mul_smul, ← Matrix.mul_assoc _ E', ← s', Matrix.smul_mul, Matrix.mul_assoc F',
      Matrix.mul_assoc F', ← castEqMatrix, ← castEqMatrix, mul_assoc _ α⁻¹, mulEqOne_2 h, mul_one]
theorem zModValuationSubring_2 (u : matrixPowerSeries e N a a' κ j x x' Γ) : matrixPowerSeries e N b b' κ' j (x.comp η) (x'.comp η') (g'.1.map x' * Γ * g⁻¹.1.map x) := by
  intro i f z
  let G : b.R ⊕ b'.R ⊕ Fin e.s.N × Fin e.s.N → ValuationSubmonoidCondition e a a' := Sum.elim (fun r => X (.inl (η r))) (Sum.elim
    (fun r => X (.inr (.inl (η' r)))) fun i => (g'.1.map (fun r => X (.inr (.inl r))) * (of fun i i' => X (.inr (.inr (i, i')))) *
      g⁻¹.1.map (fun r => X (.inl r)) : FlipCondition e.s.N (ValuationSubmonoidCondition e a a')) i.1 i.2)
  have k : ∀ (A : Type) [CommRing A] (j : e.W →+* A) x x' Γ, val e a a' j x x' Γ (bind₁ G f) =
      val e b b' j (x.comp η) (x'.comp η') (g'.1.map x' * Γ * g⁻¹.1.map x) f := fun A _ j x x' Γ => by
    refine (eval₂Hom_bind₁ j _ G f).trans (congrArg (eval₂ j · f) (funext fun i => ?_))
    rcases i with i | i | i <;> simp [G, mul_apply, -coe_units_inv]
  rw [← k]
  refine u i _ fun β y ξ finiteIndexInProof Γ' ⟨d', γ, γ', τ, w, r1, r2, addBound, zMod_4, hboundaryEq, hideal, baseInProof_2, baseInProof_4, hENNRealIdentity_3⟩ v => (z _ _ _ _ _
    ⟨_, _, _, τ, w, c.mul_left r1, mulApplyOfRealAdd h r2, mulApplyOfRealAdd h' addBound, by rw [zMod_4, mulIdentity_6], hboundaryEq, hideal, baseInProof_2, baseInProof_4, ?_⟩
    (matrixInProof_339 h3 m m' c l expLeNorm h h' o o' t v)).trans (k _ e.ι ξ finiteIndexInProof Γ').symm.dvd
  rw [mul_assoc, ← mul_assoc α⁻¹, mulEqOne_2 h, one_mul, mul_assoc, hENNRealIdentity_3, mul_assoc]
omit h3 m m' c l expLeNorm h h' o o' t
theorem atTopMemSubMembership : InjectiveCondition := subringGt_3.mono fun _ h3 _ _ _ _ _ _ _ _ _ _ _ _ _ => ⟨fun _ _ β => ⟨bindEqAlgebraMap_2 β, mapZeroMapPow β, fun s r h i f t =>
  powDvdA s r i _ (unfoldSearchProcedureGt β f ▸ h i f t)⟩, fun h => ⟨fun _ _ β => algebraMapEqCastRingHom β h, fun P => ⟨dvdZeroMatrixIff P h, matrixIffEval_2 (dvdZeroMatrixIff P h)⟩,
    fun _ c => matrixInProof_333 c h, fun _ _ _ _ _ _ _ _ _ _ _ _ _ m' c l expLeNorm m k k' o o' t => zModValuationSubring_2 h3 m m' c l expLeNorm k k' o o' t h⟩⟩

end PureShimura.PadicFrobenius.X
