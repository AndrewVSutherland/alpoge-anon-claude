import P.ShafarevichVarieties.ReductionOfIdeals.FramesData
import P.ShafarevichVarieties.ReductionOfIdeals.VanishingIdealIff
import P.ShafarevichVarieties.ReductionOfIdeals.TransitionMap
import P.ShafarevichVarieties.AffinePatches.HfMemUnionLeft
import P.ShafarevichVarieties.ReductionOfIdeals.ValuationBound
set_option autoImplicit false

noncomputable section
open MvPolynomial Filter SmoothHypersurfaces ProjectiveVarieties.EventuallyAndSubringClassTheory ProjectiveVarieties.B ProjectiveVarieties.B.ValuationMapSumLtTheory IntermediateField Arithmetic.BombieriLang
namespace ProjectiveVarieties.D

theorem elimMonoDerivationMap : CramerGeneratesSolutionsGlobalData → ValuationSubringValuationCondition_2 → IsLocalRingValuationSubringCondition → primeAlgebraicNumbers → DerivationMatrixCondition_3 := by
  intro toLexIdentity cp natDegreeEqQ hp K ι _ _ _ s p m x ψ τ f _ algebraicIndependentElim _ hF δ du
  classical
  have elimMono : ∀ D : Fin p → Derivation ℚ K K, (∀ a b, D a (τ b) = if a = b then 1 else 0) → ∀ u ∈ adjoin ℚ (Set.range τ), ∀ a,
      D a u = δ a u ∧ δ a u ∈ adjoin ℚ (Set.range τ) := fun D d u h a => by
    obtain ⟨c, c1, c2⟩ := colIdentityMemValuationSubring.differentialEqAevalAeval h
    have e : ∀ D : Fin p → Derivation ℚ K K, (∀ a b, D a (τ b) = if a = b then 1 else 0) → D a u = c a := fun D d => by simpa [d] using c2 K (.id K) (D a)
    rw [e D d, e δ du]
    exact ⟨rfl, c1 a⟩
  obtain ⟨J, hJImpl⟩ : ∃ J : {u : Fin p → K // matrixDependent δ u ≠ 0 ∧ ∀ i, u i ∈ adjoin ℚ (Set.range τ)} → K, ∀ u, J u = matrixDependent δ u := ⟨_, fun _ => rfl⟩
  have J0Impl : ∀ u, J u ≠ 0 := fun u => (hJImpl u).trans_ne u.2.1
  have scInProof_8 : ∀ u, J u ∈ adjoin ℚ (Set.range τ) := fun u => by
    rw [hJImpl, matrixDependent, Matrix.det_apply']
    exact sum_mem fun σ _ => mul_mem (intCast_mem _ _) (prod_mem fun i _ => div_mem (elimMono δ du _ (u.2.2 i) _).2 (u.2.2 i))
  have fr : ∀ O : ValuationSubring K, Over ℚ O → ∃ u ξ, ξ ≠ 0 ∧ ξ ∈ O ∧ (∀ a, f * ackMembership τ a / (J u * ξ) ^ m ∈ O) ∧
      (ValuationCondition ψ O x → O.valuation ξ < 1 ∨ ∀ i, O.valuation (u.1 i) = 1) := fun O o => by
    obtain ⟨ρ, ⟨q, z, t, z0, e, l⟩, hρ⟩ := hF O o
    obtain ⟨u, D, u1, d1, j0Impl, j1Impl⟩ := natDegreeEqQ ℚ K O _ p _ (Finset.univ.image z) o (DetPermuteInvLtOneTheory.linearIndependentMemSubmodule τ algebraicIndependentElim)
    replace d1 : ∀ a i, D a (τ i) = if a = i then 1 else 0 := d1
    obtain ⟨I, n, hI⟩ := DetPermuteInvLtOneTheory.factorialBound O o (Matrix.of t) (Matrix.of fun i b => D b (z i) / z i) (Matrix.ext fun a b => by
      rw [Matrix.one_apply, Matrix.mul_apply]
      exact ((e (D b) a).symm.trans (d1 b a)).trans (if_congr eq_comm rfl rfl)) ρ l
    rw [← Matrix.det_transpose, show ((Matrix.of fun i b => D b (z i) / z i).submatrix I id).transpose.det = matrixDependent D fun i => z (I i) from rfl] at n hI
    obtain ⟨j2Impl, hValuationSubringGtPowerSeries⟩ := j1Impl (fun i => z (I i)) fun i => Finset.mem_image_of_mem _ (Finset.mem_univ _)
    rw [show matrixDependent D u = matrixDependent δ u from congrArg Matrix.det (Matrix.ext fun a i => congrArg (· / u i) (elimMono D d1 _ (u1 i) a).1)] at j0Impl j2Impl hValuationSubringGtPowerSeries
    have v0 := O.valuation.pos_iff.2 j0Impl
    refine ⟨⟨u, j0Impl, u1⟩, _, div_ne_zero n j0Impl, (O.valuation_le_one_iff _).1 ((map_div₀ _ _ _).trans_le ((div_le_one₀ v0).2 j2Impl)), fun i => ?_, fun g =>
      or_iff_not_imp_right.2 fun r => (map_div₀ _ _ _).trans_lt ((div_lt_one₀ v0).2 (hValuationSubringGtPowerSeries (not_forall.1 r) fun i => (z0 _).2 g))⟩
    rw [hJImpl, mul_div_cancel₀ _ j0Impl]
    exact hI m _ (hρ i)
  have totalDegreeIffEval : ∀ (O : ValuationSubring K) u ξ a, ξ ≠ 0 → ξ ∈ O → f * ackMembership τ a / (J u * ξ) ^ m ∈ O → f * ackMembership τ a / J u ^ m ∈ O := fun O u ξ a n r h => by
    have := mul_mem h (pow_mem r m)
    rwa [mul_pow, ← div_div, div_mul_cancel₀ _ (pow_ne_zero m n)] at this
  have lo : SubmoduleCondition τ f := DetPermuteInvLtOneTheory.vanishingIdealIff _ fun O o => by
    obtain ⟨u, ξ, a, b, c, -⟩ := fr O fun q => o _ (IntermediateField.algebraMap_mem _ q)
    have := mul_mem (totalDegreeIffEval O u ξ 0 a b (c 0)) (pow_mem (o _ (scInProof_8 u)) m)
    rwa [div_mul_cancel₀ _ (pow_ne_zero m (J0Impl u)), show ackMembership τ 0 = 1 from rfl, mul_one] at this
  obtain ⟨L, hL⟩ : ∃ L : Subfield K, ∀ y, y ∈ L ↔ SubmoduleCondition τ y := ⟨(algebraicClosure (adjoin ℚ (Set.range τ)) K).toSubfield, fun _ => mem_algebraicClosure_iff⟩
  have reprInProof : ∀ y ∈ adjoin ℚ (Set.range τ), y ∈ L := fun y h => (hL y).2 (isAlgebraic_algebraMap (⟨y, h⟩ : adjoin ℚ (Set.range τ)))
  have hPrimrecSuccEqZero_10 : ∀ a, ackMembership τ a ∈ L := Fin.cases (one_mem L) fun a => reprInProof _ (subset_adjoin ℚ _ ⟨a, rfl⟩)
  have continuousLinearMapProj_3 : ∀ u a, f * ackMembership τ a / J u ^ m ∈ L := fun u a => div_mem (mul_mem ((hL f).2 lo) (hPrimrecSuccEqZero_10 a)) (pow_mem (reprInProof _ (scInProof_8 u)) m)
  obtain ⟨s₀, M, H, M0, c₀⟩ := valuationIdentity_6 toLexIdentity.smoothHypersurfaces_2 hp (fun u => Finset.univ.image fun a => (⟨_, continuousLinearMapProj_3 u a⟩ : L)) ∅ fun O o _ => by
    obtain ⟨O', e⟩ := colIdentityMemValuationSubring.ext L.subtype O
    obtain ⟨u, ξ, a, b, c, -⟩ := fr O' fun q => L.subtype.toRatAlgHom.commutes q ▸ (e _).2 (o q)
    exact ⟨u, Finset.coe_image.trans_le (Set.image_subset_iff.2 fun i _ => (e _).1 (totalDegreeIffEval O' u ξ i a b (c i)))⟩
  obtain ⟨u₀, -⟩ := fr ⊤ fun _ => trivial
  have ce : ∀ O : ValuationSubring K, ∃ (A A' : Finset K) (n : ℕ) (u : _) (ξ : K), 0 < n ∧ ξ ≠ 0 ∧ ((∀ a ∈ A, a ∈ O) ∧ ∀ b ∈ A', O.valuation b < 1) ∧
      ∀ O' : ValuationSubring K, ((∀ a ∈ A, a ∈ O') ∧ ∀ b ∈ A', O'.valuation b < 1) → ¬ O'.valuation n < 1 → (∀ i, x i ∈ O') →
        (∃ l, ¬ O'.valuation (aeval x (ψ l)) < 1) → ξ ∈ O' ∧ (∀ a, f * ackMembership τ a / (J u * ξ) ^ m ∈ O') ∧ (O'.valuation ξ < 1 ∨ ∀ i, O'.valuation (u.1 i) = 1) := fun O => by
    by_cases c1 : ∃ n : ℕ, 0 < n ∧ O.valuation n < 1
    · obtain ⟨n, a, b⟩ := c1
      exact ⟨∅, {(n : K)}, n, u₀, 1, a, one_ne_zero, by simpa using b, fun O' h r => (r (h.2 _ (Finset.mem_singleton_self _))).elim⟩
    have o : Over ℚ O := elimBound_3 fun n a b => c1 ⟨n, a, b⟩
    by_cases c2 : ∀ i, x i ∈ O
    swap
    · obtain ⟨i, c2⟩ := not_forall.1 c2
      have n0 : x i ≠ 0 := fun z => c2 (z ▸ zero_mem O)
      exact ⟨∅, {(x i)⁻¹}, 1, u₀, 1, one_pos, one_ne_zero, ⟨by simp, fun b r => Finset.mem_singleton.1 r ▸ (matrixAckMembership n0).2 c2⟩,
        fun O' h _ r => ((matrixAckMembership n0).1 (h.2 _ (Finset.mem_singleton_self _)) (r i)).elim⟩
    by_cases c3Impl : ∃ l, O.valuation (aeval x (ψ l)) = 1
    swap
    · exact ⟨∅, Finset.univ.image fun l => aeval x (ψ l), 1, u₀, 1, one_pos, one_ne_zero, ⟨by simp, Finset.forall_mem_image.2 fun l _ =>
        ((O.valuation_le_one_iff _).2 (aevalMemAdjoin_3 O o c2 _)).lt_of_ne fun r => c3Impl ⟨l, r⟩⟩, fun O' h _ _ ⟨l, r⟩ => (r (h.2 _ (Finset.mem_image_of_mem _ (Finset.mem_univ l)))).elim⟩
    obtain ⟨u, ξ, a, b, c, d⟩ := fr O o
    obtain ⟨W, w1Impl, w2Impl, submoduleExpSym⟩ : ∃ W : Finset K, ξ ∈ W ∧ (∀ a, f * ackMembership τ a / (J u * ξ) ^ m ∈ W) ∧ ∀ i, u.1 i ∈ W ∧ (u.1 i)⁻¹ ∈ W := Eventually.exists (f := atTop) (by
      simp only [eventually_and, eventually_all, eventually_finset_mem_atTop, implies_true, and_self])
    have k : ∀ O' : ValuationSubring K, (∀ a ∈ W.filter (· ∈ O), a ∈ O') → ∀ y ∈ W, y ∈ O → y ∈ O' := fun O' h y r t => h y (Finset.mem_filter.2 ⟨r, t⟩)
    exact ⟨W.filter (· ∈ O), W.filter (O.valuation · < 1), 1, u, ξ, one_pos, a, ⟨fun _ r => (Finset.mem_filter.1 r).2, fun _ r => (Finset.mem_filter.1 r).2⟩, fun O' h _ _ _ =>
      ⟨k O' h.1 _ w1Impl b, fun i => k O' h.1 _ (w2Impl i) (c i), (d ⟨c2, c3Impl⟩).imp (fun r => h.2 _ (Finset.mem_filter.2 ⟨w1Impl, r⟩)) fun r i => (DetPermuteInvLtOneTheory.detNeAlgebraMap _ _).2
        (((DetPermuteInvLtOneTheory.detNeAlgebraMap _ _).1 (r i)).imp_right (And.imp (k O' h.1 _ (submoduleExpSym i).1) (k O' h.1 _ (submoduleExpSym i).2)))⟩⟩
  choose A A' n u ξ n0 hOneIdentity_16 c1 c2 using ce
  obtain ⟨s₁, c₁⟩ := cp K _ A A' fun O => ⟨O, c1 O⟩
  obtain ⟨S, S0, S1⟩ : ∃ S : Finset _, s₀ ⊆ S ∧ ∀ O ∈ s₁, u O ∈ S := ⟨s₀ ∪ s₁.image u, Finset.subset_union_left, fun O r => Finset.mem_union_right _ (Finset.mem_image_of_mem _ r)⟩
  obtain ⟨T, t1, t2, t3Impl, univPiFinset, ltOfLeOfNeSubAddCancel⟩ : ∃ T : Finset K, (∀ y ∈ H, y.1 ∈ T) ∧ f ∈ T ∧ (∀ a, ackMembership τ a ∈ T) ∧ (∀ u ∈ S, J u ∈ T ∧ (∀ a, f * ackMembership τ a / J u ^ m ∈ T) ∧ ∀ i, u.1 i ∈ T) ∧
      ∀ O ∈ s₁, ξ O ∈ T ∧ ∀ a, f * ackMembership τ a / (J (u O) * ξ O) ^ m ∈ T := Eventually.exists (f := atTop) (by
    simp only [eventually_and, eventually_all, eventually_all_finset, eventually_finset_mem_atTop, implies_true, and_self])
  have P0 : 0 < ∏ O ∈ s₁, n O := Finset.prod_pos fun O _ => n0 O
  obtain ⟨c, e, he⟩ : ∃ (c : ℕ) (e : Fin c → _), ∀ u ∈ S, ∃ j, e j = u := ⟨_, fun j => S.equivFin.symm j, fun u r => ⟨S.equivFin ⟨u, r⟩, by simp⟩⟩
  refine ⟨c, (∏ O ∈ s₁, n O) * M, fun j => (e j).1, fun j => J (e j), T.filter (· ∈ L), T, by positivity, lo, fun j => ⟨hJImpl _, J0Impl _, (e j).2.2⟩,
    fun g r => (hL g).1 (Finset.mem_filter.1 r).2, fun B F _ _ ev v hT ⟨φ, logHeightLeFinrank⟩ => ?_⟩
  have hB : ∀ y ∈ T, y ∈ L → y ∈ B := fun y a b => hT (Finset.mem_coe.2 (Finset.mem_filter.2 ⟨a, b⟩))
  have ex : ∀ a, ∀ y ∈ B, y ≠ 0 → f * ackMembership τ a / y ^ m ∈ B → v (ev f * ev (ackMembership τ a)) = v (ev (f * ackMembership τ a / y ^ m)) * v (ev y) ^ m := fun a y r n t => by
    rw [← map_pow, ← map_mul, ← searchProcedureMvPolynomial logHeightLeFinrank (hB _ t2 ((hL f).2 lo)) (hB _ (t3Impl a) (hPrimrecSuccEqZero_10 a)), show ev y ^ m = ev (y ^ m) from
      ((logHeightLeFinrank (⟨y, r⟩ ^ m)).trans ((map_pow φ _ m).trans (congrArg (· ^ m) (logHeightLeFinrank ⟨y, r⟩).symm))).symm, ← searchProcedureMvPolynomial logHeightLeFinrank t (pow_mem r m), div_mul_cancel₀ _ (pow_ne_zero m n)]
  have JB := fun u r => hB _ (univPiFinset u r).1 (reprInProof _ (scInProof_8 u))
  have gBImpl := fun u r a => hB _ ((univPiFinset u r).2.1 a) (continuousLinearMapProj_3 u a)
  obtain ⟨ar, finrankEqProd⟩ := c₀ (B.comap L.subtype.toRatAlgHom) F (φ.comp (L.subtype.restrict (B.comap L.subtype.toRatAlgHom) B fun _ h => h)) (fun y => ev y) v
    (fun y => logHeightLeFinrank ⟨y.1, y.2⟩) (fun y r => hB _ (t1 y r) y.2) (by simp)
  refine ⟨fun ha => ?_, fun sumLeMul => ⟨?_, fun supportEqUpdate v1 hx ⟨l, hψ⟩ => ?_⟩⟩
  · obtain ⟨g, r, h⟩ := ar ha
    obtain ⟨j, rfl⟩ := he g (S0 r)
    exact ⟨j, fun a => (ex a _ (JB _ (S0 r)) (J0Impl _) (gBImpl _ (S0 r) a)).trans_le (mul_le_mul_of_nonneg_right ((h _ (Finset.mem_image_of_mem _ (Finset.mem_univ a))
      (gBImpl _ (S0 r) a)).trans (Nat.cast_le.2 (Nat.le_mul_of_pos_left M P0))) (by positivity))⟩
  · obtain ⟨g, r, h⟩ := finrankEqProd sumLeMul
    obtain ⟨j, rfl⟩ := he g (S0 r)
    refine ⟨j, fun a => ?_⟩
    rw [map_mul, ex a _ (JB _ (S0 r)) (J0Impl _) (gBImpl _ (S0 r) a), ← mul_assoc]
    exact mul_le_of_le_one_left (by positivity) ((mul_le_mul_of_nonneg_right (castMulMapMulLe sumLeMul (Dvd.intro_left _ rfl)) (v.nonneg _)).trans
      (h _ (Finset.mem_image_of_mem _ (Finset.mem_univ a)) (gBImpl _ (S0 r) a)))
  · obtain ⟨O, o⟩ := surjectiveIffValuation B.toSubring φ sumLeMul
    have o' : ∀ y ∈ B, (y ∈ O ↔ v (ev y) ≤ 1) ∧ (O.valuation y < 1 ↔ v (ev y) < 1) := fun y r => by rw [logHeightLeFinrank ⟨y, r⟩]; exact o ⟨y, r⟩
    have dBImpl : ∀ y ∈ T, y ∈ O → y ∈ B := fun y a b => by_contra fun r => ((supportEqUpdate y a).resolve_left r).elim fun d z =>
      (matrixAckMembership fun w : y = 0 => r (w ▸ zero_mem B)).1 ((o' _ d).2.2 (by rw [z, map_zero]; exact one_pos)) b
    obtain ⟨O₁, r, h⟩ := c₁ O
    have aevalSubalgebraCoe := fun i => (hx i).1
    obtain ⟨k1Impl, k2Impl, k3⟩ := c2 O₁ O h (fun z => ((o' _ (natCast_mem B _)).2.1 z).not_ge ((v1.symm.trans_le (castMulMapMulLe sumLeMul ((Finset.dvd_prod_of_mem n r).mul_right _))).trans_eq
      (congrArg v ((logHeightLeFinrank (n O₁)).trans (map_natCast φ _)).symm))) (fun i => (o' _ (aevalSubalgebraCoe i)).1.2 (hx i).2)
      ⟨l, fun z => ((o' _ (aevalMemAdjoin_3 B B.algebraMap_mem aevalSubalgebraCoe _)).2.1 z).ne (aevalIdentity_401 logHeightLeFinrank aevalSubalgebraCoe _ ▸ hψ)⟩
    have r' := S1 _ r
    have b1Impl := dBImpl _ (ltOfLeOfNeSubAddCancel _ r).1 k1Impl
    have b2Impl := fun a => dBImpl _ ((ltOfLeOfNeSubAddCancel _ r).2 a) (k2Impl a)
    obtain ⟨j, q⟩ := he _ r'
    rw [← q] at r' k2Impl k3 b2Impl
    rcases k3 with z | z
    · refine ⟨j, ev (ξ O₁), .inl ((o' _ b1Impl).2.1 z), fun a => ?_⟩
      rw [ex a _ (mul_mem (JB _ r') b1Impl) (mul_ne_zero (J0Impl _) (hOneIdentity_16 _)) (b2Impl a), searchProcedureMvPolynomial logHeightLeFinrank (JB _ r') b1Impl]
      exact mul_le_of_le_one_left (by positivity) ((o' _ (b2Impl a)).1.1 (k2Impl a))
    · refine ⟨j, 1, .inr ⟨rfl, fun i => ?_⟩, fun a => ?_⟩
      · have w := o' _ (hB _ ((univPiFinset _ r').2.2 i) (reprInProof _ ((e j).2.2 i)))
        exact le_antisymm (w.1.1 ((O.valuation_le_one_iff _).1 (z i).le)) (not_lt.1 fun t => (w.2.2 t).ne (z i))
      · rw [mul_one, ex a _ (JB _ r') (J0Impl _) (gBImpl _ r' a)]
        exact mul_le_of_le_one_left (by positivity) ((o' _ (gBImpl _ r' a)).1.1 (totalDegreeIffEval O _ _ a (hOneIdentity_16 _) k1Impl (k2Impl a)))
end ProjectiveVarieties.D
