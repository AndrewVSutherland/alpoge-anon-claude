import P.SiegelModularVarieties.TangentSpaceHeights.ValuationBoundEvalIff
import P.SiegelModularVarieties.TangentSpaceHeights.SubringPadicAlgCl

set_option autoImplicit false

noncomputable section
namespace OptimalSubvarieties.hPowIdentity_8
open Matrix SiegelModularVarieties SiegelModularVarieties.hPowIdentity_8 OptimalSubvarieties.ThetaGaloisOrbits
open SiegelModularVarieties.GaloisOrbitLemmas (LtImpl aevalIdentity_2 matrixInProof_49 SubringValuationCondition finrankBound)
open SiegelModularVarieties.IntegralClosureBounds (subringInProof_15 subringInProof_12 submoduleMatrix_5 val mvPolynomialInProof_8 ModelInProof)
variable {g r : ℕ}

lemma powDistinct_5 {F Λ : Type} [Field F] (R : Subring F) [IsLocalRing R] {z : F} (z0 : z ≠ 0) (x : Λ → F)
    (key : ∀ V : ValuationSubring F, R ≤ V.toSubring → ∃ (m : Λ) (D : ℕ) (k : ℤ), 0 < D ∧
      (∀ m', V.valuation (x m') ≤ V.valuation (x m)) ∧ V.valuation (x m) ^ D = V.valuation z ^ k)
    {ι : Type} [Finite ι] [Nonempty ι] (O : ι → ValuationSubring F) (hO : ∀ i, R ≤ (O i).toSubring)
    (hz : ∀ i, (O i).valuation z < 1)
    (hR : ∀ m (D : ℕ) (k : ℤ), (∀ i, x m ^ D / z ^ k ∈ O i) → x m ^ D / z ^ k ∈ R) :
    ∃ (m : Λ) (D : ℕ) (k : ℤ), 0 < D ∧ ∃ f ∈ R, f⁻¹ ∈ R ∧ f ≠ 0 ∧ f * z ^ k = x m ^ D := by
  have evalIff_4 : ∀ V : ValuationSubring F, 0 < V.valuation z := fun V => by simpa [zero_lt_iff] using z0
  choose m D k D0Impl top eq using fun i => key (O i) (hO i)
  obtain ⟨j, hj⟩ := Finite.exists_min fun i => (k i : ℚ) / D i
  have mem : ∀ m', x m' ^ D j / z ^ k j ∈ R := fun m' => hR _ _ _ fun i => by
    have := hj i
    rw [div_le_div_iff₀ (by exact_mod_cast D0Impl j) (by exact_mod_cast D0Impl i)] at this
    have le : k j * D i ≤ k i * D j := by exact_mod_cast this
    rw [← ValuationSubring.valuation_le_one_iff, map_div₀, map_pow, map_zpow₀, div_le_one₀ (zpow_pos (evalIff_4 _) _)]
    refine (pow_le_pow_left₀ zero_le' (top i m') _).trans
      ((pow_le_pow_iff_left₀ zero_le' zero_le' (D0Impl i).ne').1 ?_)
    rw [pow_right_comm, eq, ← zpow_natCast, ← zpow_natCast, ← _root_.zpow_mul, ← _root_.zpow_mul]
    exact zpow_le_zpow_right_of_le_one₀ (evalIff_4 _) (hz i).le le
  obtain ⟨V, hV, hVdisj, hl⟩ := rMembership_5 R (O j) (hO j)
  obtain ⟨m', D', k', D1, top', eq'⟩ := key V hV
  have e1 : (O j).valuation (x m') = (O j).valuation (x (m j)) := le_antisymm (top j m') (algebraMapEqRatFunc hVdisj (top' _))
  have e2 : (O j).valuation (x m') ^ D' = (O j).valuation z ^ k' := by
    rw [← map_pow, ← map_zpow₀] at eq' ⊢
    exact le_antisymm (algebraMapEqRatFunc hVdisj eq'.le) (algebraMapEqRatFunc hVdisj eq'.ge)
  have e3Impl : k' * D j = k j * D' := zpow_right_injective₀ (evalIff_4 _) (hz j).ne (by
    change (O j).valuation z ^ _ = (O j).valuation z ^ _
    rw [_root_.zpow_mul, _root_.zpow_mul, ← e2, ← eq, e1, zpow_natCast, zpow_natCast, pow_right_comm])
  have e4 : V.valuation (x m') ^ D j = V.valuation z ^ k j :=
    (pow_left_inj₀ zero_le' zero_le' D1.ne').1 (by
      rw [pow_right_comm, eq', ← zpow_natCast, ← zpow_natCast, ← _root_.zpow_mul, ← _root_.zpow_mul, e3Impl])
  have e5 : V.valuation (x m' ^ D j / z ^ k j) = 1 := by
    rw [map_div₀, map_pow, map_zpow₀, e4, div_self (zpow_pos (evalIff_4 V) _).ne']
  refine ⟨m', D j, k j, D0Impl j, _, mem m', hl _ (mem m') ?_, fun c => ?_, div_mul_cancel₀ _ (zpow_ne_zero _ z0)⟩
  · rw [← ValuationSubring.valuation_le_one_iff, map_inv₀, e5, inv_one]
  · rw [c, map_zero] at e5; exact zero_ne_one e5

theorem summableBound (sys : MatrixCoreConditionCondition) (act : SubgroupCoreConditionCondition_2) (hsuImpl : CharZeroIsAlgClosedCondition_28) (H : IntegralClosureBounds.CharZeroIsAlgClosedCondition_15) : CharZeroIsAlgClosedCondition_36 := by
  intro g r M m n lw 𝕃 _ _ _ I c₀ C t T₁ T₂ S X Z T ξ ev N L e G 𝓗 w O D _ hL ok gt aMembership t0 v1 hw mm hO hz polynomialMvPolynomial ex
  have h := D.mod
  obtain ⟨κ, padicAlgCl_21, hκ, v2, -, nIdentity_3⟩ := subMembership lw.1 v1
  obtain ⟨c, hs⟩ := hsuImpl g r M m n lw
  obtain ⟨-, hU, fd, -⟩ := hs 𝕃 I c₀ C t S X Z T ξ ev N G L D hL ok
  have hLNonneg := hL.pos
  have matrixVandermondeEq : w.valuation (((2 * N) ^ X ^ c : ℕ) : ℂ) = 1 := by
    rw [Nat.cast_pow, Nat.cast_mul, map_pow, map_mul, Nat.cast_ofNat, v2, nIdentity_3, one_mul, one_pow]
  have g0Impl : (2 * N) ^ X ^ c ≠ 0 := by have := h.pos; positivity
  have zeroLocusGt : ∀ {b y : 𝕃}, (2 * N) ^ X ^ c * b * y ∈ subringInProof_15 T → ((2 * N) ^ X ^ c : ℕ) * (b * y) ∈ subringInProof_15 T := fun hy => by
    rwa [Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat, ← mul_assoc]
  have x : ∀ i, ξ i ∈ subringPadicAlgCl (G.K L T ξ) ev w := fun i => fMembership_22 nIdentity_3 (h.hs i).1
  have algebraMapInl_3 : ∀ i, ξ i ∈ G.K L T ξ := fun i => IntermediateField.subset_adjoin _ _ (.inl (.inl (.inl ⟨i, rfl⟩)))
  have e1 : ∀ a, submoduleInProof_39 L a → G.U L a ∈ G.K L T ξ := fun a b => IntermediateField.subset_adjoin _ _ (.inl (.inr ⟨a, b, rfl⟩))
  have e2 : ∀ a, submoduleInProof_39 L a → G.U' L a ∈ G.K L T ξ := fun a b => IntermediateField.subset_adjoin _ _ (.inr ⟨a, b, rfl⟩)
  have totalDegreeGt := aMembershipPosMem h
  have logBound_4 := IntegralClosureBounds.aMembershipSubringMembershipMem T 0
  rcases t with ⟨U, c₁⟩ | ⟨Z', a', c₁⟩
  · obtain ⟨γ, st, k, hk⟩ := ex rfl
    refine ⟨γ, st, ⟨k, hk⟩, mm γ st ⟨k, fun y hy => ?_⟩⟩
    have hy' := submoduleInProof_405 hy (inrNatAddEq ((act g r M lw c₀ γ st.1 fun i j => dvd_trans (by norm_num) (st.2 i j)).2.1 L) y)
    have a1 := zeroLocusGt (hU y hy 0 (.inl rfl)).1
    have a2 := zeroLocusGt (hU _ hy' 0 (.inl rfl)).2
    rw [pow_zero, one_mul] at a1 a2
    have q1Impl := aMembership_5 g0Impl a1
    have q2Impl := aMembership_5 g0Impl a2
    have b1Impl := (gt.2 y hy).1
    have b2Impl := (gt.2 _ hy').2
    rw [IntegralClosureBounds.algebraMapInProof_2 _ (pow_mem logBound_4 e) q1Impl, IntegralClosureBounds.valuationEqUnder _ logBound_4, mul_right_inj' (pow_ne_zero e t0)] at b1Impl
    rw [IntegralClosureBounds.algebraMapInProof_2 _ (pow_mem logBound_4 e) q2Impl, IntegralClosureBounds.valuationEqUnder _ logBound_4, mul_right_inj' (pow_ne_zero e t0)] at b2Impl
    have := valuationLtOne_70 (subsetAdjoinAddMemMem hO) polynomialMvPolynomial (sub_mem (fMembership_22 matrixVandermondeEq a1) (mul_mem (pow_mem (x _) k) (fMembership_22 matrixVandermondeEq a2)))
      (sub_mem (e1 y hy) (mul_mem (pow_mem (algebraMapInl_3 _) k) (e2 _ hy'))) (sub_mem q1Impl (mul_mem (pow_mem (totalDegreeGt _) k) q2Impl)) (hk y hy)
    rwa [IntegralClosureBounds.valuationBound_11 _ q1Impl (mul_mem (pow_mem (totalDegreeGt _) k) q2Impl), IntegralClosureBounds.algebraMapInProof_2 _ (pow_mem (totalDegreeGt _) k) q2Impl,
      IntegralClosureBounds.valuationEqUnder _ (totalDegreeGt _), h.optionEquivLeftEqAeval, b1Impl, b2Impl] at this
  · obtain ⟨N', s, hs, nlImpl, hH, hq⟩ := mm
    refine ⟨N', s, hs, nlImpl, hH, fun a ha => ?_⟩
    obtain ⟨-, a0, -, -, mvPolynomialEqDet, hZImpl, hρ, -⟩ := D.ty
    obtain ⟨Q, -, eQImpl⟩ := D.div
    obtain ⟨⟨-, hT, -, n0, -, rat⟩, ok⟩ := ok
    obtain ⟨root, subIsSymm⟩ := ok L hL
    obtain ⟨S0, inlInr_2⟩ := subringMatrix_6 sys hLNonneg.ne' hT n0
    have S1 : subringInProof_5 (2 * L) (G.ζ L) (G.U' L) := subringInProof_5.comapSubmodule G.j G.j.injective (by
      simpa only [root, fun a => (subIsSymm a).2] using S0)
    have submoduleMatrix : rootsInProof (2 * L) (G.U' L) := fun a => (inlInr_2 a).imp fun m hm c => hm (by rw [← (subIsSymm _).2, c, map_zero])
    have lowOnePoint : ξ I.z ≠ 0 := fun c => D.ne (by rw [← h.optionEquivLeftEqAeval, c, IntegralClosureBounds.valueEqZero_2])
    have b4Impl : submoduleInProof_39 L ((4 : ℤ) • a) := ⟨a, ha, fun j => rfl⟩
    have hSubmoduleIdentity_50 : ∀ η, submoduleInProof_39 L ((4 : ℤ) • a + (2 * L : ℤ) • inrGtEqMatrix η) := fun η =>
      submoduleInProof_405 b4Impl (by rw [map_add, map_smul wt (2 * L : ℤ), addEqZero_7, smul_zero, add_zero])
    obtain ⟨o, μ, hμ, expInProof_15⟩ := submoduleIffEvalIff.1 b4Impl
    have := isLocalRingToSubring (E := G.K L T ξ) h hw
    have key : ∀ V : ValuationSubring 𝕃, subringPadicAlgCl (G.K L T ξ) ev w ⊓ (G.K L T ξ).toSubring ≤ V.toSubring →
        ∃ (η : LtImpl g) (D : ℕ) (k : ℤ), 0 < D ∧ (∀ η', V.valuation (G.U' L ((4 : ℤ) • a + (2 * L : ℤ) • inrGtEqMatrix η')) ≤
          V.valuation (G.U' L ((4 : ℤ) • a + (2 * L : ℤ) • inrGtEqMatrix η))) ∧
          V.valuation (G.U' L ((4 : ℤ) • a + (2 * L : ℤ) • inrGtEqMatrix η)) ^ D = V.valuation (ξ I.z) ^ k := fun V hV => by
      obtain ⟨ψ, t⟩ := S1.matrixGtEval V.valuation submoduleMatrix (by omega) (valuationEqOne_27 V (ofNat_mem V 2)
        (hV ⟨fMembership_22 (k := 2) (by simpa using v2) (by simpa using one_mem (subringInProof_15 T)), (G.K L T ξ).inv_mem (ofNat_mem _ 2)⟩)
        (mul_inv_cancel₀ two_ne_zero))
      have base : ∀ o c, ∃ n : ℤ, ψ ((L : ℤ) • inrGtEqMatrix c + (L : ℤ) • (4 : ℤ) • -vAddRingChar g (evalIff_4 o)) ^ a' (none, c₁) =
          V.valuation (ξ I.z) ^ n := fun o c => by
        obtain ⟨η, hη⟩ := t.ex ((L : ℤ) • inrGtEqMatrix c + (L : ℤ) • (4 : ℤ) • -vAddRingChar g (evalIff_4 o))
        obtain ⟨c', k, mvPolynomialInProof, hk⟩ := nNeEvalIff sys hT n0 hκ hLNonneg.ne' padicAlgCl_21 o (c + (2 : ℤ) • η)
        have eq : V.valuation (G.U' L ((L : ℤ) • inrGtEqMatrix (c + (2 : ℤ) • η) + (L : ℤ) • (4 : ℤ) • -vAddRingChar g (evalIff_4 o))) =
            V.valuation (ξ (I.u (o, c'))) := powLeftInjZeroLeEq _ mvPolynomialInProof (G.j.injective (by
          rw [map_pow, map_pow, (subIsSymm _).2, hk, ← mvPolynomialEqDet]; exact congrArg (· ^ k) (rat _).2.symm))
        rw [show (L : ℤ) • inrGtEqMatrix c + (L : ℤ) • (4 : ℤ) • -vAddRingChar g (evalIff_4 o) + (2 * L : ℤ) • inrGtEqMatrix η =
          (L : ℤ) • inrGtEqMatrix (c + (2 : ℤ) • η) + (L : ℤ) • (4 : ℤ) • -vAddRingChar g (evalIff_4 o) by (try simp only [inrGtIdentity, addEqSub_4, addIdentity_299, mapSmulElim, oneIdentity_58]) <;> module, eq] at hη
        have nz : (o, c') ∉ Z' := fun m => t.ne _ (by rw [← hη, hZImpl _ m, map_zero])
        refine ⟨a' (o, c'), ?_⟩
        rw [← hη, ← map_pow, (hρ _ nz).1, map_mul, map_pow,
          valuationEqOne_27 V (hV ⟨x _, algebraMapInl_3 _⟩) (hV ⟨x _, algebraMapInl_3 _⟩) (hρ _ nz).2, mul_one, zpow_natCast]
      obtain ⟨D', D0Impl, hD⟩ := t.isUnitGtElim (by exact_mod_cast hL) (by omega) ((4 : ℤ) • -vAddRingChar g (evalIff_4 o))
        ((Valuation.ne_zero_iff _).2 lowOnePoint) _ fun c => ⟨by
          simpa only [evalIffEqZero_3, neg_zero, smul_zero, add_zero] using base none c, base o c⟩
      obtain ⟨k, hk⟩ := hD (pp ((4 : ℤ) • a)) (-μ) (by rwa [abs_neg])
      rw [t.congr (b := (4 : ℤ) • a)
        (by simp only [map_add, map_smul, map_neg, addEqA, valueEqZero_707, neg_zero, smul_zero, add_zero])
        (by rw [expInProof_15]; simp only [map_add, map_smul, map_neg, addEqZero_7, wIdentity_11]; module)] at hk
      obtain ⟨η, hη⟩ := t.ex ((4 : ℤ) • a)
      exact ⟨η, _, k, Nat.mul_pos D0Impl a0, fun η' => (t.le _ η').trans hη.ge, by rw [hη, hk]⟩
    let ι := {φ : G.K L T ξ →ₐ[submoduleMatrix_5 T] 𝕃 // ∃ σ : 𝕃 ≃ₐ[submoduleMatrix_5 T] 𝕃, finrankBound (G.K L T ξ) σ = φ ∧ O.valuation (σ (ξ I.z)) < 1 ∧
      SubringValuationCondition T (G.K L T ξ) ev w (GaloisOrbitLemmas.natDegreeNeEval_2 O σ)}
    choose σ s1 s2 s3Impl using fun i : ι => i.2
    have : Nonempty ι := ⟨⟨_, 1, rfl, hz, polynomialMvPolynomial⟩⟩
    obtain ⟨η, D', k, D0Impl, f, f1, f2, pairIdentity, efImpl⟩ := powDistinct_5 _ lowOnePoint _ key (fun i : ι => GaloisOrbitLemmas.natDegreeNeEval_2 O (σ i))
      (fun i => le_trans inf_le_left (toSubringBound (sysMem hO _) (s3Impl i))) (fun i => (comapIffValuation_6 O _ _).2 (s2 i)) fun η D k hi => by
        have submoduleZMod := (G.K L T ξ).div_mem (pow_mem (e2 _ (hSubmoduleIdentity_50 η)) D) (zpow_mem (algebraMapInl_3 I.z) k)
        have u1 : T 0 ^ X ^ c * G.U' L ((4 : ℤ) • a + (2 * L : ℤ) • inrGtEqMatrix η) ∈ subringPadicAlgCl (G.K L T ξ) ev w :=
          fMembership_22 matrixVandermondeEq (zeroLocusGt (hU _ (hSubmoduleIdentity_50 η) _ (.inr le_rfl)).2)
        obtain ⟨j, hj⟩ : ∃ j : ℕ, T 0 ^ j / ξ I.z ^ k ∈ subringPadicAlgCl (G.K L T ξ) ev w := by
          obtain ⟨j, rfl | rfl⟩ := Int.eq_nat_or_neg k
          · refine ⟨j, ?_⟩
            rw [zpow_natCast, ← div_pow, div_eq_of_eq_mul lowOnePoint (eQImpl.trans (mul_comm _ _))]
            exact pow_mem (IntegralClosureBounds.aevalMemAdjoin _ x Q) j
          · refine ⟨0, ?_⟩
            rw [_root_.zpow_neg, zpow_natCast, pow_zero, div_inv_eq_mul, one_mul]; exact pow_mem (x _) j
        refine ⟨algebraMapMemJ H h hw hO submoduleZMod (k := X ^ c * D + j) ?_ fun ρ t => ?_, submoduleZMod⟩
        · have := mul_mem (pow_mem u1 D) hj
          rw [mul_pow, ← pow_mul] at this
          rw [pow_add]; convert this using 1; ring
        · have le := toSubringBound (sysMem hO ρ) t
          rcases (((GaloisOrbitLemmas.natDegreeNeEval_2 O ρ).valuation_le_one_iff _).2 (le (x I.z))).eq_or_lt with c | c
          · obtain ⟨η', D', k', D1, top, eq⟩ := key _ (le_trans inf_le_left le)
            rw [c, _root_.one_zpow, pow_eq_one_iff_of_nonneg zero_le' D1.ne'] at eq
            refine ((GaloisOrbitLemmas.natDegreeNeEval_2 O ρ).valuation_le_one_iff _).1 ?_
            rw [map_div₀, map_zpow₀, c, _root_.one_zpow, div_one, map_pow]
            exact pow_le_one' ((top η).trans eq.le) D
          · have c' := (comapIffValuation_6 O _ _).1 c
            have e := DFunLike.congr_fun (s1 ⟨_, ρ, rfl, c', t⟩) ⟨_, submoduleZMod⟩
            exact (congrArg (· ∈ O) e).mp (hi ⟨_, ρ, rfl, c', t⟩)
    have le := toSubringBound (subsetAdjoinAddMemMem hO) polynomialMvPolynomial
    refine ⟨η, D', k, ⟨D0Impl, ?_⟩, hq a η D' k ha ⟨D0Impl, ?_⟩⟩
    · rw [← map_pow, ← efImpl, map_mul, map_zpow₀, valuationEqOne_27 O (le f1.1) (le f2.1) (mul_inv_cancel₀ pairIdentity), one_mul]
    · obtain ⟨i, j, rfl⟩ : ∃ i j : ℕ, k = i - j := ⟨k.toNat, (-k).toNat, (Int.toNat_sub_toNat_neg k).symm⟩
      have adjoinMembership := mul_mem (pow_mem (aMembership _ (hSubmoduleIdentity_50 η)).2 D') (pow_mem (totalDegreeGt I.z) j)
      have powIdentityMembership := mul_mem (pow_mem (pow_mem logBound_4 e) D') (pow_mem (totalDegreeGt I.z) i)
      have e' : f * ((T 0 ^ e) ^ D' * ξ I.z ^ i) =
          (T 0 ^ e * G.U' L ((4 : ℤ) • a + (2 * L : ℤ) • inrGtEqMatrix η)) ^ D' * ξ I.z ^ j := by
        rw [mul_pow, ← efImpl, zpow_sub₀ lowOnePoint, zpow_natCast, zpow_natCast]; field_simp
      have := le_antisymm (valuationBound_67 h hw f1.1 adjoinMembership powIdentityMembership e') (valuationBound_67 h hw f2.1 powIdentityMembership adjoinMembership (by rw [← e', inv_mul_cancel_left₀ pairIdentity]))
      rw [IntegralClosureBounds.algebraMapInProof_2 _ (pow_mem (aMembership _ (hSubmoduleIdentity_50 η)).2 D') (pow_mem (totalDegreeGt I.z) j),
        IntegralClosureBounds.algebraMapInProof_2 _ (pow_mem (pow_mem logBound_4 e) D') (pow_mem (totalDegreeGt I.z) i), IntegralClosureBounds.valuationEqUnder _ (aMembership _ (hSubmoduleIdentity_50 η)).2,
        IntegralClosureBounds.valuationEqUnder _ (pow_mem logBound_4 e), IntegralClosureBounds.valuationEqUnder _ logBound_4, IntegralClosureBounds.valuationEqUnder _ (totalDegreeGt _), IntegralClosureBounds.valuationEqUnder _ (totalDegreeGt _), h.optionEquivLeftEqAeval,
        (gt.2 _ (hSubmoduleIdentity_50 η)).2, mul_pow, mul_assoc, map_mul, map_mul w.valuation (_ ^ D') (_ ^ i),
        mul_right_inj' ((Valuation.ne_zero_iff _).2 (pow_ne_zero _ (pow_ne_zero _ t0))), map_mul, map_pow, map_pow,
        map_pow] at this
      have s0 := (Valuation.ne_zero_iff w.valuation).2 D.ne
      rw [zpow_sub₀ s0, zpow_natCast, zpow_natCast, eq_div_iff (pow_ne_zero _ s0), this]

end OptimalSubvarieties.hPowIdentity_8
