import P.SiegelModularVarieties.ThetaValueFields.TendstoGtSym
set_option autoImplicit false

noncomputable section
namespace SiegelModularVarieties.GaloisOrbitLemmas.R
open Matrix Complex Filter Topology
open SiegelModularVarieties.SequenceOfBlowupsCondition (submoduleInProof_9 sym isTranscendenceBasisEqTrdeg submoduleInProof_11 inrIdentitySubmodule ZModTailDistSigData MvPolynomialSubgroupMemZeroLocusData HsInProof inrIdentity submoduleInProof_13 castAddNatAdd)
open SiegelModularVarieties.IntegralClosureBounds (IC subringInProof_15 subringInProof_12 submoduleMatrix_5 val mvPolynomialInProof_8 ModelInProof HsImpl submoduleInProof_10)
variable {g M m n : ℕ}

theorem analyticAtSymSubmatrix (j : Bool) (v : submoduleInProof_9 (g + g)) : AnalyticAt ℂ (symSubmatrix j) v := by
  refine analyticAt_pi_iff.2 fun p => ?_
  simp only [symSubmatrix, isTranscendenceBasisEqTrdeg, sym, submatrix_apply, of_apply]
  split_ifs <;> exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) _).analyticAt v
theorem symGt_5 (H : MatrixSubmoduleCondition_2) (maxNumInProof : AnalyticOnNhdSymCondition) (hM : 0 < M) (h4 : 4 ∣ M) {r : ℝ} {y : Fin n → ℂ} {β : ℂ → submoduleInProof_9 g} {c₀ : toLexInProof g M}
    (hβ : AnalyticOnNhd ℂ β HsInProof) (h : ∀ u ∈ HsInProof, sym (β u) ∈ pNeEval g ∧ spanBound M (sym (β u)) c₀ ≠ 0 ∧
      ∀ c, matrixIdentity_3 M c₀ (sym (β u)) c ∈ subringInProof_12 (mvPolynomialEqLam r y u)) {l : ℕ} (hl : 0 < l) (a : LtImpl g) :
    AnalyticOnNhdPolynomialCondition r y fun u => detNeAlgebraMap l c₀ (sym (β u)) a := by
  refine algebraicIndependentIffLinear.2 ⟨fun u hu => ((maxNumInProof g _ _ (h u hu).1).comp (hβ u hu)).div ((maxNumInProof g _ _ (h u hu).1).comp (hβ u hu))
    (h u hu).2.1, fun u hu => ?_⟩
  have h1 := (powMembership_36 hM h4 (by omega) (matrixSubgroup H hl c₀ (h u hu).1) _ fun b c hc => by
    rw [matrixIdentityIdentity_8 hM hl hc]; exact (h u hu).2.2 c).2 a
  have h2 := mul_mem (IntegralClosureBounds.subringMembership_4 (mvPolynomialEqLam r y u) ((2 : ℚ) ^ g)⁻¹) h1
  push_cast at h2
  rwa [inv_mul_cancel_left₀ (pow_ne_zero _ two_ne_zero)] at h2
theorem pts_3 (H : MatrixSubmoduleCondition_2) (maxNumInProof : AnalyticOnNhdSymCondition) : SubringCharZeroCondition_5 := by
  rintro g M m n ⟨-, ⟨𝒯, ⟨hM, h4, -⟩, -⟩, -⟩ L _ _ _ I c₀ T ξ Y J 𝒮 Γ ρ r y β - hξ C B
  have h1 : ∀ u ∈ HsInProof, ∀ i, (β u).2 i ∈ subringInProof_12 (mvPolynomialEqLam r y u) := fun u hu i => by
    obtain ⟨-, φ, a, b⟩ := C.pts _ (B.2 u hu)
    have a' : mvPolynomialEqLam r y u = _ := a
    rw [a', show (β u).2 i = _ from b i]
    exact IntegralClosureBounds.aMemO_2.2 fun O h h' => IntegralClosureBounds.aMemO_2.1 (mvPolynomialAevalMem φ (hξ i)) O (fun k => by simpa only [finSuccEquivIdentity] using h (finSuccEquiv n k)) h'
  have h2 : ∀ j, AnalyticOnNhd ℂ (fun u => symSubmatrix j (β u).1) HsInProof := fun j u hu =>
    (analyticAtSymSubmatrix j _).comp (analyticAt_fst.comp (B.1 u hu))
  refine ⟨fun i => algebraicIndependentIffLinear.2 ⟨fun u hu => analyticAt_pi_iff.1 (analyticAt_snd.comp (B.1 u hu)) i, fun u hu => h1 u hu i⟩,
    fun l hl a => ⟨symGt_5 H maxNumInProof hM h4 (h2 false) (fun u hu => ?_) hl a, symGt_5 H maxNumInProof hM h4 (h2 true) (fun u hu => ?_) hl a⟩⟩
  · obtain ⟨a1, -, a2, -, -, a3⟩ := (C.pts _ (B.2 u hu)).1
    exact ⟨a1, a2, fun c => (a3 c).1 ▸ h1 u hu _⟩
  · obtain ⟨-, a1, -, a2, -, a3⟩ := (C.pts _ (B.2 u hu)).1
    exact ⟨a1, a2, fun c => (a3 c).2 ▸ h1 u hu _⟩

section
variable {σ L : Type} [Field L] [CharZero L] {T : σ → L} {l : ℕ} {ζ : ℤ → L} {U : LtImpl g → L}
theorem injectiveMatrixSubgroupEq (H : MatrixSubmoduleCondition_2) (hM : 0 < M) (hl : 0 < l) (j : L →+* ℂ) {c₀ : toLexInProof g M} {τ : Pt g} (hτ : τ ∈ pNeEval g)
    (h1 : ∀ k, j (ζ k) = matrixInProof_49 (2 * l) k) (h2 : ∀ a, j (U a) = detNeAlgebraMap l c₀ τ a) {x : toLexInProof g M → L}
    (h3 : ∀ c, j (x c) = matrixIdentity_3 M c₀ τ c) : EvenAevalIdentityValuationData (2 * (l : ℤ)) ζ U ∧
      ∀ (b : LtImpl g) (c : toLexInProof g M), (∀ i, 4 * ((c i : ℕ) : ℤ) = M * b i) → U ((l : ℤ) • b) = x c :=
  ⟨hPowIdentity_8.evenMapMul j j.injective (by simp only [h1, h2]; exact matrixSubgroup H hl c₀ hτ),
    fun b c hc => j.injective (by rw [h2, h3, matrixIdentityIdentity_8 hM hl hc])⟩
theorem aMembership_35 (hM : 0 < M) (h4 : 4 ∣ M) (hl : 0 < l) (S : EvenAevalIdentityValuationData (2 * (l : ℤ)) ζ U) {D : ℕ} {B : ℝ}
    (h : ∀ (b : LtImpl g) (c : toLexInProof g M), (∀ i, 4 * ((c i : ℕ) : ℤ) = M * b i) → HsImpl T (U ((l : ℤ) • b)) D B) :
    (∀ k, HsImpl T (ζ k) 0 1) ∧ ∀ a, HsImpl T (2 ^ g * U a) D (2 ^ g * 2 ^ g * B) := by
  obtain ⟨a1, a2⟩ := powMembership_36 hM h4 (by omega) S _ fun b c hc => (h b c hc).1
  have a3 : ∀ a, U a ∈ subringInProof_12 T := fun a => aMembership_5 (N := 2 ^ g) (by positivity) (by exact_mod_cast a2 a)
  have h0 : 2 * (l : ℤ) ≠ 0 := by omega
  have S' : ∀ φ : subringInProof_12 T →+* ℂ, EvenAevalIdentityValuationData (2 * (l : ℤ)) (fun k => val φ (ζ k)) fun a => val φ (U a) := fun φ => by
    simp only [IntegralClosureBounds.valInProof φ (a3 _), IntegralClosureBounds.valInProof φ (IntegralClosureBounds.aMembership_6 (a1 _))]
    exact hPowIdentity_8.evenMapMulGt (hPowIdentity_8.evenMapMul (subringInProof_12 T).subtype Subtype.val_injective S) φ
  have z : ∀ (φ : subringInProof_12 T →+* ℂ) k, ‖val φ (ζ k)‖ = 1 := fun φ k =>
    norm_eq_one_of_pow_eq_one (hPowIdentity_8.natAbsEqOne (S' φ) k) (by have := Int.natAbs_pos.2 h0; positivity)
  refine ⟨fun k => ⟨a1 k, fun φ ρ _ _ => by simp [z]⟩, fun a => ⟨a2 a, fun φ ρ h1 h2 => ?_⟩⟩
  have b := hPowIdentity_8.valuationBound_14 (S' φ) h0 (B := B * ρ ^ D) (fun x => by
    obtain ⟨c, b, k, e, hc⟩ := bEqAdd hM h4 ((2 : ℤ) • x)
    obtain ⟨j, hj⟩ := addEqMul_26 (S' φ) b k
    rw [mul_comm 2, mul_smul, e]
    refine (congrArg norm hj).trans_le ?_
    rw [norm_mul, z, one_mul]; exact (h b c hc).2 φ ρ h1 h2) a
  have e : (2 : L) ^ g = ((2 ^ g : ℕ) : L) := by push_cast; rfl
  rw [e, IntegralClosureBounds.algebraMapInProof_2 φ (natCast_mem _ _) (a3 a), IntegralClosureBounds.padicValNatIdentity, norm_mul, mul_assoc, mul_assoc]
  simpa using b
theorem eMembership_9 {K : Type} [Field K] [Algebra K L] (hl : 0 < l) (S : EvenAevalIdentityValuationData (2 * (l : ℤ)) ζ U) (E : IntermediateField K L)
    (h1 : ζ 1 ∈ E) (h2 : ∀ a : idealMvPowerSeries_2 g → Fin (4 * l), U (fun i => (a i : ℕ)) ∈ E) : (∀ k, ζ k ∈ E) ∧ ∀ a, U a ∈ E := by
  have a1 : ∀ k : ℕ, ζ k ∈ E := fun k => by rw [← mul_one (k : ℤ), hPowIdentity_8.mulEqPow_5 S]; exact pow_mem h1 k
  have a2 : ∀ k, ζ k ∈ E := fun k => by
    obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg k
    · exact a1 k
    · rw [eq_inv_of_mul_eq_one_right (hPowIdentity_8.mulEqOne_39 S k)]; exact inv_mem (a1 k)
  refine ⟨a2, fun a => ?_⟩
  have h0 : (0 : ℤ) < 4 * l := by omega
  have : ∀ i, ∃ (b : Fin (4 * l)) (k : ℤ), a i = (b : ℕ) + 2 * (2 * l) * k := fun i => by
    have p := Int.emod_nonneg (a i) h0.ne'
    have q := Int.emod_lt_of_pos (a i) h0
    refine ⟨⟨(a i % (4 * l)).toNat, by omega⟩, a i / (4 * l), ?_⟩
    rw [Int.toNat_of_nonneg p]; linear_combination -Int.emod_add_mul_ediv (a i) (4 * l)
  choose b k e using this
  rw [show a = (fun i => ((b i : ℕ) : ℤ)) + (2 * (2 * (l : ℤ))) • k from funext e, S.mapsToIdentity]
  exact mul_mem (a2 _) (h2 b)
end
theorem powBoundInProof_975 (g m : ℕ) : ∃ c : ℕ, ∀ X l : ℕ, 2 ≤ X → m + 1 + ((4 * l) ^ (g + g) + (4 * l) ^ (g + g)) ≤ (X + l) ^ c ∧
    g + g + X ≤ X ^ c := by
  refine ⟨(m + 1 + ((4 + 1) * (g + g) + (4 + 1) * (g + g) + 1) + 1) + (g + g + 1 + 1), fun X l hX => ⟨?_, ?_⟩⟩
  · have hW : (2 : ℝ) ≤ X + l := by exact_mod_cast hX.trans (Nat.le_add_right X l)
    have a := ThetaGaloisAction.univIdentitySupIdentityEq (by positivity) (ThetaGaloisAction.ofIsomorphicEquiv hW (Nat.cast_nonneg l) (ThetaGaloisAction.bLePow_2 hW 4) (n := 1) (by simp)) (g + g)
    exact_mod_cast ThetaGaloisAction.monotoneInProof hW (ThetaGaloisAction.singleEqMul hW (ThetaGaloisAction.bLePow_2 hW (m + 1)) (ThetaGaloisAction.singleEqMul hW a a)) (Nat.le_add_right _ _)
  · have hW : (2 : ℝ) ≤ X := by exact_mod_cast hX
    exact_mod_cast ThetaGaloisAction.monotoneInProof hW (ThetaGaloisAction.singleEqMul hW (ThetaGaloisAction.bLePow_2 hW (g + g)) (pow_one _).ge) (Nat.le_add_left _ _)
theorem hsuImpl (H : MatrixSubmoduleCondition_2) : CharZeroIsAlgClosedCondition_23 := by
  intro g M m n expInProof_148 hM
  obtain ⟨c, hc⟩ := powBoundInProof_975 g m
  refine ⟨c, fun L _ _ _ I c₀ S X Z T ξ ev N l G subringInProof_17 hX ho ok => ?_⟩
  have hl := ho.pos
  have h4 : 4 ∣ M := Dvd.dvd.trans ⟨4, rfl⟩ expInProof_148
  obtain ⟨a1, a2, -, -, -, a3⟩ := ok.loc
  obtain ⟨s1, s2⟩ := injectiveMatrixSubgroupEq H hM hl G.j a1 ok.root (fun a => (ok.sys a).1) fun c => (a3 c).1
  obtain ⟨t1, t2⟩ := injectiveMatrixSubgroupEq H hM hl G.j a2 ok.root (fun a => (ok.sys a).2) fun c => (a3 c).2
  obtain ⟨z, p⟩ := aMembership_35 hM h4 hl (hPowIdentity_8.mulGt_6 s1 N) fun b c hc => by rw [s2 b c hc]; exact subringInProof_17.hs _
  obtain ⟨-, p'⟩ := aMembership_35 hM h4 hl (hPowIdentity_8.mulGt_6 t1 N) fun b c hc => by rw [t2 b c hc]; exact subringInProof_17.hs _
  obtain ⟨n1, n2Impl⟩ := hc X l hX
  have toNNRealSubmodule : (2 : ℝ) ^ g * 2 ^ g * 2 ^ X ≤ 2 ^ X ^ c := by
    rw [← pow_add, ← pow_add]; exact pow_le_pow_right₀ one_le_two n2Impl
  let x : (Fin m ⊕ Unit) ⊕ ((idealMvPowerSeries_2 g → Fin (4 * l)) ⊕ (idealMvPowerSeries_2 g → Fin (4 * l))) → L :=
    Sum.elim (Sum.elim (fun i => N * ξ i) fun _ => G.ζ 1)
      (Sum.elim (fun a => 2 ^ g * (N * G.U fun i => (a i : ℕ))) fun a => 2 ^ g * (N * G.U' fun i => (a i : ℕ)))
  refine ⟨fun k => (z k).1, fun a => ⟨mul_assoc (2 ^ g : L) N _ ▸ (p a).1, mul_assoc (2 ^ g : L) N _ ▸ (p' a).1⟩,
    _, inferInstance, x, by simpa using n1, le_antisymm ?_ ?_, ?_⟩
  · have hx : ∀ i, x i ∈ IntermediateField.adjoin (submoduleMatrix_5 T) (Set.range x) := fun i =>
      IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
    generalize IntermediateField.adjoin (submoduleMatrix_5 T) (Set.range x) = E at hx ⊢
    have d : ∀ (k : ℕ) (a : L), 0 < k → k * a ∈ E → a ∈ E := fun k a hk h => by
      have := mul_mem (inv_mem (natCast_mem E k)) h
      rwa [inv_mul_cancel_left₀ (by exact_mod_cast hk.ne')] at this
    have d2 : ∀ a : L, 2 ^ g * (N * a) ∈ E → a ∈ E := fun a h =>
      d N a subringInProof_17.pos (d (2 ^ g) _ (by positivity) (by exact_mod_cast h))
    obtain ⟨b1Impl, b2Impl⟩ := eMembership_9 hl s1 E (hx (.inl (.inr ()))) fun a => d2 _ (hx (.inr (.inl a)))
    obtain ⟨-, b3Impl⟩ := eMembership_9 hl t1 E (hx (.inl (.inr ()))) fun a => d2 _ (hx (.inr (.inr a)))
    refine IntermediateField.adjoin_le_iff.2 ?_
    rintro _ (((⟨i, rfl⟩ | ⟨k, rfl⟩) | ⟨a, rfl⟩) | ⟨a, rfl⟩)
    exacts [d N _ subringInProof_17.pos (hx (.inl (.inl i))), b1Impl k, b2Impl a, b3Impl a]
  · refine IntermediateField.adjoin_le_iff.2 ?_
    rintro _ ⟨(i | i) | (a | a), rfl⟩
    · exact mul_mem (natCast_mem _ N) (G.x T ξ i).2
    · exact IntermediateField.subset_adjoin _ _ (Or.inl (Or.inl (Or.inr ⟨1, rfl⟩)))
    · exact mul_mem (pow_mem (ofNat_mem _ 2) g) (mul_mem (natCast_mem _ N) (G.a T ξ _).2)
    · exact mul_mem (pow_mem (ofNat_mem _ 2) g) (mul_mem (natCast_mem _ N) (G.b T ξ _).2)
  · rintro ((i | i) | (a | a))
    · exact (subringInProof_17.hs i).mono (by omega) (pow_le_pow_right₀ one_le_two (by omega))
    · exact (z 1).mono (Nat.zero_le _) (one_le_pow₀ one_le_two)
    · exact (p _).mono (by omega) toNNRealSubmodule
    · exact (p' _).mono (by omega) toNNRealSubmodule

end SiegelModularVarieties.GaloisOrbitLemmas.R
