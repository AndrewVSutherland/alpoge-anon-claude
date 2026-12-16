import P.SiegelThetaBounds.ThetaMapImages.WithReducibleLtAckRight
import P.SiegelThetaBounds.IntegralClosureBounds.MonomialEqPow

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace PureShimura.H.IsPrimeMvPolynomialCondition
open SiegelModularVarieties.IntegralClosureBounds PureShimura.N PureShimuraBounds.IdealMvPolynomialCondition_6
open SiegelOptimalBounds (E rBound addIdentity_3 monotoneNatOfLeSuccXBoundLe ContainsSpecialLinearImpl)
attribute [local irreducible] SiegelOptimalBounds.E
variable {K : Type} [Field K] [CharZero K] [IsAlgClosed K] {n X Y : ℕ}

def CardSubringCondition (x : Fin n → K) (Φ : Finset K) (Y : ℕ) : Prop := ∃ (Ψ B : Finset K) (N A : ℕ), Φ ⊆ Ψ ∧ 0 < N ∧
  (0 < A ∧ N ≤ Y ∧ A ≤ Y ∧ Ψ.card ≤ Y) ∧ (∀ ψ ∈ Ψ, ψ ≠ 0 ∧ subringInProof_5 x ψ Y) ∧ (∀ b ∈ B, subringInProof_5 x b Y) ∧
    ∀ a, ∃ t, subgroupInProof x Ψ B N a t ∧ ∀ i, subringInProof_5 t (A * x i) Y
section
open Polynomial
theorem existsCardSubring {x : Fin n → K} {φ : K} (h : subringInProof_5 x φ X) : ∃ s : Finset K, s.card ≤ X ∧ (∀ r ∈ s, subringInProof_5 x r X) ∧
    ∀ (L : Type) [Field L] (j : K →+* L) (ι : L ≃+* L), (∀ i, ι (j (x i)) = j (x i)) → ∃ r ∈ s, j r = ι (j φ) := by
  classical
  obtain ⟨P, finsuppAntidiagIffDegree, e⟩ := h
  have p0 := (finsuppAntidiagIffDegree.1.map (mvPolynomialInProof_8 x)).ne_zero
  obtain ⟨s, s1, s2⟩ := cardEqNatDegree finsuppAntidiagIffDegree x
  refine ⟨s, s1, fun r hr => ⟨P, finsuppAntidiagIffDegree, (s2 r).1 hr⟩, fun L _ j ι hι => ?_⟩
  have z : ((P.map (mvPolynomialInProof_8 x)).map j).IsRoot (ι (j φ)) := by
    have := congrArg ((ι : L →+* L).comp j) e
    rwa [hom_eval₂, map_zero, show ((ι : L →+* L).comp j).comp (mvPolynomialInProof_8 x) = j.comp (mvPolynomialInProof_8 x) from RingHom.ext
      (aevalMemAdjoin (((ι : L →+* L).comp j).eqLocus j) hι), ← eval_map, ← Polynomial.map_map] at this
  obtain ⟨r, hr⟩ := (IsAlgClosed.splits _).mem_range_of_isRoot p0 z
  exact ⟨r, (s2 r).2 ((eval_map _ _).symm.trans ((isRoot_map_iff j.injective).1 (hr ▸ z))), hr⟩

theorem mvPolynomialEqProd_12 {x : Fin (n + 1) → K} (hx : AlgebraicIndependent ℚ x) {F : MvPolynomial (Fin (n + 1)) ℤ} (subfieldInProof_4 : F ≠ 0) (hX : ContainsSpecialLinearImpl X)
    (toExtInProof : n + 1 ≤ X) (hF : hMap_9.matrixInProof_9 F X) : ∃ (x' : Fin n → K) (P : Finset K) (y : K) (N : ℕ) (S : Multiset K) (μ : ℕ) (ν : ℤ) (k : ℕ), 0 < N ∧
      (N ≤ E 5 X ∧ P.card ≤ E 5 X ∧ ∀ i, subringInProof_5 (fun o : Option (Fin n) => o.elim y x') (μ * x i) (E 5 X)) ∧
      (∀ i, subringInProof_5 x (x' i) (E 5 X)) ∧ subringInProof_5 x y (E 5 X) ∧ y ∈ P ∧ (∀ p ∈ P, p ≠ 0 ∧ subringInProof_5 x' (p - y) (E 5 X)) ∧
      (∀ A : Subring K, (∀ i, x' i ∈ A) → y ∈ A → (N : K)⁻¹ ∈ A → ∀ i, x i ∈ A) ∧ (∀ p ∈ S, p ∈ P) ∧ μ ∣ N ∧ ν ∣ N ∧
      (μ : ℤ) ^ k * mvPolynomialInProof_8 x F = ν * S.prod := by
  classical
  obtain ⟨c, ν, Q, hValuePos_28, hc, hd, dX, hl, hQ, ev⟩ := hMap_9.mvPolynomialDvdAeval subgroupInProof_6.valuationEqOne_3 ForAllDataInProof.mvPolynomialDvdAeval subfieldInProof_4 hF
  replace ev := ev K (fun i => x i - c i * (x 0 / c 0)) (x 0 / c 0)
  simp only [sub_add_cancel] at ev
  have c0 : (c 0 : K) ≠ 0 := Nat.cast_ne_zero.2 (hc 0).1.ne'
  replace hQ : ∀ k, hMap_9.matrixInProof_9 (Q.coeff k) (E 1 X) := fun k => hMap_9.matrixInProof_46 (hQ k) (expIdentity_5 hX)
  have h1 := hX.E 1
  have h2 := h1.E 1
  have h3 := h2.E 1
  have l1 := rBound 1 X
  have l2Impl := rBound 1 (E 1 X)
  have expLeNorm := rBound 1 (E 1 (E 1 X))
  have addBound_3 : E 1 (E 1 (E 1 (E 1 (E 1 X)))) ≤ E 5 X := by simp only [addIdentity_3]; rfl
  have logLeMul : E 1 (E 1 (E 1 X)) ≤ E 5 X := ((rBound 1 _).trans (rBound 1 _)).trans addBound_3
  have mvPolynomialBound_4 : ∀ i, c i ≤ E 1 (E 1 X) := fun i => (le_trans (hc i).2 (expIdentity_5 hX)).trans l2Impl
  have hLtPowSelfIdentity : ν.natAbs ≤ E 1 (E 1 X) := le_trans (hMap_9.natAbsLePow_3 (hl ▸ hQ _)) (expIdentity_5 h1)
  have c1 := mvPolynomialBound_4 0
  obtain ⟨x', hx'⟩ : ∃ x' : Fin n → K, ∀ i, x' i = c 0 * x i.succ - c i.succ * x 0 := ⟨_, fun _ => rfl⟩
  have hw : ∀ i, subringInProof_5 x' (c 0 * (x i - c i * (x 0 / c 0))) (E 1 (E 1 X)) := fun i => by
    refine Fin.cases ?_ (fun i => ?_) i
    · rw [mul_div_cancel₀ _ c0, sub_self, mul_zero]
      exact subringInProof_105 h2
    · rw [mul_sub, mul_left_comm, mul_div_cancel₀ _ c0, ← hx']
      exact subringInProof_151 h2 i
  have lc : mvPolynomialInProof_8 (fun i => x i - c i * (x 0 / c 0)) Q.leadingCoeff = ν := by rw [leadingCoeff, hd, hl, eq_intCast, map_intCast]
  have hr : ∀ ρ ∈ (Q.map (mvPolynomialInProof_8 fun i => x i - c i * (x 0 / c 0))).roots,
      subringInProof_5 x' (c 0 ^ hMap_9.rtImpl (E 1 (E 1 X)) * (ν * ρ)) (E 1 (E 1 (E 1 X))) := fun ρ h => mulIdentityCard _ _ K x' _ _ _ _ h2 (by rw [Fintype.card_fin]; omega)
    (hc 0).1 c1 hw (lc ▸ lead h1 (by omega) hQ ((eval_map _ ρ).symm.trans (isRoot_of_mem_roots h)))
  have matrixInProof_81 := (card_roots' (Q.map (mvPolynomialInProof_8 fun i => x i - c i * (x 0 / c 0)))).trans (natDegree_map_le.trans (hd.le.trans dX))
  rw [(IsAlgClosed.splits _).eval_eq_prod_roots, leadingCoeff_map_of_leadingCoeff_ne_zero _
    (lc ▸ Int.cast_ne_zero.2 hValuePos_28), lc] at ev
  generalize (Q.map (mvPolynomialInProof_8 fun i => x i - c i * (x 0 / c 0))).roots = Z at hr ev matrixInProof_81
  obtain ⟨M, mulBoundInProof_3⟩ : ∃ M, M = c 0 ^ hMap_9.rtImpl (E 1 (E 1 X)) * (ν * ν).natAbs := ⟨_, rfl⟩
  have M0 : 0 < M := mulBoundInProof_3 ▸ mul_pos (pow_pos (hc 0).1 _) (Int.natAbs_pos.2 (mul_ne_zero hValuePos_28 hValuePos_28))
  have MX : M * c 0 * ν.natAbs ≤ E 1 (E 1 (E 1 X)) := by rw [mulBoundInProof_3, Int.natAbs_mul]; exact expIdentity_5 h2
  have M1Impl : M ≤ E 1 (E 1 (E 1 X)) := by rw [mulBoundInProof_3, Int.natAbs_mul]; exact expIdentity_5 h2
  have hM : (M : K) = c 0 ^ hMap_9.rtImpl (E 1 (E 1 X)) * (ν * ν) := by
    rw [mulBoundInProof_3, Nat.cast_mul, Nat.cast_pow, ← Int.cast_natCast (Int.natAbs _), Int.natAbs_of_nonneg (mul_self_nonneg ν), Int.cast_mul]
  have ln : ∀ {τ : Type} [Fintype τ] {T : τ → K} {a b z : K} (u v : ℤ), subringInProof_5 T a (E 1 (E 1 (E 1 X))) → subringInProof_5 T b (E 1 (E 1 (E 1 X))) →
      u.natAbs ≤ E 1 (E 1 (E 1 X)) → v.natAbs ≤ E 1 (E 1 (E 1 X)) → z = u * a - v * b → subringInProof_5 T z (E 5 X) :=
    fun u v a b c d e => e ▸ (a.natDegreeNeEval h3 b u v c d).mono addBound_3
  have m0 : (M : K) ≠ 0 := Nat.cast_ne_zero.2 M0.ne'
  have inlInr_2 : 0 < M * c 0 * ν.natAbs := mul_pos (mul_pos M0 (hc 0).1) (Int.natAbs_pos.2 hValuePos_28)
  refine ⟨x', insert (M * x 0) (Z.map fun ρ => M * c 0 * (x 0 / c 0 - ρ)).toFinset, M * x 0, _,
    Z.map fun ρ => M * c 0 * (x 0 / c 0 - ρ), M * c 0, ν, Z.card, inlInr_2, ⟨MX.trans logLeMul, (Finset.card_insert_le _ _).trans
      ((Nat.succ_le_succ ((Multiset.toFinset_card_le _).trans ((Multiset.card_map _ _).trans_le matrixInProof_81))).trans
        (le_trans (expIdentity_5 (a := X + 1) hX) (by omega))), Fin.cases (ln (c 0) 0 (subringInProof_151 h3 none) (subringInProof_105 h3) (c1.trans expLeNorm) (Nat.zero_le _)
          (by simp only [Option.elim]; push_cast; ring)) fun i => ln M (-c i.succ) (subringInProof_151 h3 (some i)) (subringInProof_151 h3 none) M1Impl
            ((Int.natAbs_neg _).trans_le ((mvPolynomialBound_4 _).trans expLeNorm)) (by simp only [Option.elim, hx']; push_cast; ring)⟩,
    fun i => ln (c 0) (c i.succ) (subringInProof_151 h3 _) (subringInProof_151 h3 _) (c1.trans expLeNorm) ((mvPolynomialBound_4 _).trans expLeNorm) (by rw [hx']; simp; rfl),
    ln M 0 (subringInProof_151 h3 0) (subringInProof_105 h3) M1Impl (Nat.zero_le _) (by simp),
    Finset.mem_insert_self _ _, fun p hp => ?_, fun A a b d => ?_, fun p h => Finset.mem_insert_of_mem (Multiset.mem_toFinset.2 h),
    dvd_mul_right _ _, Int.natAbs_dvd.1 (Int.natCast_dvd_natCast.2 (dvd_mul_left _ _)), ?_⟩
  · obtain rfl | hp := Finset.mem_insert.1 hp
    · exact ⟨mul_ne_zero m0 (hx.ne_zero 0), by rw [sub_self]; exact subringInProof_105 (hX.E 5)⟩
    obtain ⟨ρ, h, rfl⟩ := Multiset.mem_map.1 (Multiset.mem_toFinset.1 hp)
    refine ⟨mul_ne_zero (mul_ne_zero m0 c0) fun e => (subfieldClosureSubfield hx).evalIffFilter subfieldInProof_4 (ev.symm.trans (mul_eq_zero_of_right _
      (Multiset.prod_eq_zero (Multiset.mem_map.2 ⟨ρ, h, e⟩)))), ?_⟩
    refine ln 0 (c 0 * ν) (hr ρ h) (hr ρ h) (Nat.zero_le _) (by rw [Int.natAbs_mul, Int.natAbs_natCast]; exact expIdentity_5 h2) ?_
    rw [hM]
    push_cast
    field_simp
    ring
  · have x0 : x 0 ∈ A := inv_mul_cancel_left₀ m0 (x 0) ▸ mul_mem (aMembership_23 d inlInr_2 ((dvd_mul_right _ _).mul_right _)) b
    refine Fin.cases x0 fun i => inv_mul_cancel_left₀ c0 (x i.succ) ▸ mul_mem (aMembership_23 d inlInr_2 ((dvd_mul_left _ _).mul_right _)) ?_
    exact sub_add_cancel (c 0 * x i.succ) (c i.succ * x 0) ▸ add_mem (hx' i ▸ a i) (mul_mem (natCast_mem _ _) x0)
  · rw [Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, aevalIdentity_32, ← ev]
    push_cast
    ring

end

theorem subfieldHcoordEach {x : Fin n → K} {Φ : Finset K} (hX : ContainsSpecialLinearImpl X) (l : E 1 (E 1 (E 1 X)) ≤ Y)
    (H : ∀ F, F ≠ 0 → hMap_9.matrixInProof_9 F (E 1 (E 1 X)) → CardSubringCondition x {mvPolynomialInProof_8 x F} Y) (actionInProof_14 : Φ.card ≤ X) (hΦ : ∀ φ ∈ Φ, φ ≠ 0 ∧ subringInProof_5 x φ X) : CardSubringCondition x Φ (E 1 Y) := by
  classical
  choose! s s0 s1 s2 using fun φ (h : φ ∈ Φ) => existsCardSubring (hΦ φ h).2
  obtain ⟨F, subfieldInProof_4, hcoordEach, hF'⟩ := mulIdentity_10 (T := x) (hX.E 1) (Φ ∪ Φ.biUnion fun φ => (s φ).image (· - φ)) ((Finset.card_union_le _ _).trans
    ((Nat.add_le_add_left (Finset.card_biUnion_le_card_mul _ _ X fun φ m => Finset.card_image_le.trans (s0 φ m)) _).trans (expIdentity_5 hX)))
    fun d h => by
    obtain h | h := Finset.mem_union.1 h
    · exact (hΦ d h).2.up 1
    obtain ⟨φ, m, h⟩ := Finset.mem_biUnion.1 h
    obtain ⟨r, h', rfl⟩ := Finset.mem_image.1 h
    exact (s1 φ m r h').intermediateFieldGt hX (hΦ φ m).2
  have hF := fun d h => (hF' d h).inrFIff
  obtain ⟨Ψ, B, N, A₁, sub, inlInr_2, ⟨A0Impl, z1Impl, z2Impl, powMemAddSubmonoid⟩, hΨ, hB, H⟩ := H F subfieldInProof_4 hcoordEach
  have hXLeY : X ≤ Y := (((rBound 1 X).trans (rBound 1 _)).trans (rBound 1 _)).trans l
  have ratFunc_6 := actionInProof_14.trans hXLeY
  have mF := sub (Finset.mem_singleton_self _)
  have h1Impl : ∀ ψ ∈ Ψ ∪ Φ, ψ ≠ 0 ∧ subringInProof_5 x ψ (E 1 Y) := fun ψ h => ((Finset.mem_union.1 h).elim (hΨ ψ) fun h =>
    (hΦ ψ h).imp_right (·.mono hXLeY)).imp_right (·.up 1)
  have h2' : ∀ b ∈ B ∪ Finset.image (mvPolynomialInProof_8 x F / ·) _, subringInProof_5 x b (E 1 Y) := fun b h => subringInProof_5.up
    ((Finset.mem_union.1 h).elim (hB b) fun h => (Finset.forall_mem_image (p := fun b => subringInProof_5 x b Y)).2 (fun d m => (hF' d m).mono l) b h) 1
  have h1 := fun ψ h => (h1Impl ψ h).imp_right subringInProof_5.inrFIff
  have h2 := fun b h => (h2' b h).inrFIff
  refine ⟨_, _, N, A₁, Finset.subset_union_right, inlInr_2, ⟨A0Impl, z1Impl.trans (rBound 1 Y), z2Impl.trans (rBound 1 Y),
    (Finset.card_union_le _ _).trans (expIdentity_5 (hX.mono hXLeY))⟩, h1Impl, h2', fun a => (H a).imp fun t mapDomainEqDegree => ⟨?_, fun i => (mapDomainEqDegree.2 i).up 1⟩⟩
  replace mapDomainEqDegree := mapDomainEqDegree.1
  have sp : InjInjectivePadicValNatData x t (Ψ ∪ Φ) Ψ (B ∪ Finset.image (mvPolynomialInProof_8 x F / ·) (Φ ∪ Φ.biUnion fun φ => (s φ).image (· - φ))) := fun L _ j ι h => by
    obtain ⟨f1, f2⟩ | ⟨ψ, m, ψ', m', b, submoduleInProof_8, e⟩ := mapDomainEqDegree.oneLtLog L j ι h
    · by_cases f : ∀ φ ∈ Φ, ι (j φ) = j φ
      · exact .inl ⟨fun ψ h => (Finset.mem_union.1 h).elim (f1 ψ) (f ψ), f2⟩
      obtain ⟨φ, m, ne⟩ : ∃ φ ∈ Φ, ι (j φ) ≠ j φ := by simpa using f
      obtain ⟨r, hr, e⟩ := s2 φ m L j ι f2
      refine .inr ⟨φ, Finset.mem_union_right _ m, _, mF, _, Finset.mem_union_right _ (Finset.mem_image_of_mem _
        (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨φ, m, Finset.mem_image_of_mem _ hr⟩))), ?_⟩
      rw [map_div₀, map_sub, e, mul_div_cancel₀ _ (sub_ne_zero.2 ne)]
    · exact .inr ⟨ψ, Finset.mem_union_left _ m, ψ', m', b, Finset.mem_union_left _ submoduleInProof_8, e⟩
  refine ⟨fun i => Finset.mem_union_left _ (mapDomainEqDegree.mem i), mapDomainEqDegree.int, fun L _ j ι h => (sp L j ι h).imp_right
    fun ⟨ψ, m, ψ', m', h⟩ => ⟨ψ, m, ψ', Finset.mem_union_left _ m', h⟩, fun L _ _ j 𝒪 z A c φ m => ?_⟩
  have M := mapDomainEqDegree.ord L j 𝒪 z A (c.mono inlInr_2 dvd_rfl (fun i => ⟨i, rfl⟩) Finset.subset_union_left)
  have az : ∀ O ∈ 𝒪, ∀ b ∈ subringInProof_15 x, j b ∈ O := fun O o b hb => aMemO.1 hb (O.comap j) (mapDomainEqDegree.int _ (fun k =>
    O.mem_of_valuation_le_one _ ((c.t1 O o k).trans (pow_le_one' (c.z1Impl O o) _)))
      (show j _ ∈ O by rw [map_inv₀, map_natCast]; exact c.submoduleMatrix O o))
  refine (Finset.mem_union.1 m).elim (M φ) fun m' => c.u4 φ m (fun O o z1Impl g integrableGt fx => (sp L j g fx).elim (·.1 φ m)
    fun ⟨ψ, h, ψ', h', b, hb, e⟩ => absurd ?_ (mulStrictBound (comapIffValuation_5 (az O o b (h2 b hb))) (integrableGt _ (az O o ψ (h1 ψ h).2))).ne) fun O o => ?_
  · rw [← map_mul, mul_comm, e, M ψ' h' O o, z1Impl, one_pow]
  · refine (pow_le_pow_of_le_one zero_le (c.z1Impl O o) (c.le _ (Finset.mem_union_left _ mF))).trans ((M _ mF O o).ge.trans ?_)
    rw [← mul_div_cancel₀ (mvPolynomialInProof_8 x F) (hΦ φ m').1, map_mul, map_mul]
    exact mul_le_of_le_one_right' (comapIffValuation_5 (az O o _ (hF φ (Finset.mem_union_left _ m'))))

theorem mvPolynomialInProof_819 (hX : ContainsSpecialLinearImpl X) (x : Fin 0 → K) (F : MvPolynomial (Fin 0) ℤ) (subfieldInProof_4 : F ≠ 0) (hF : hMap_9.matrixInProof_9 F X) : CardSubringCondition x {mvPolynomialInProof_8 x F} (E 1 X) := by
  obtain ⟨c, rfl⟩ := MvPolynomial.C_surjective (Fin 0) F
  have c0 : c ≠ 0 := MvPolynomial.C_ne_zero.1 subfieldInProof_4
  have s : subringInProof_5 x (mvPolynomialInProof_8 x (.C c)) (E 1 X) := (adjoinIffIdeal hX hF).up 1
  rw [eq_intCast, map_intCast] at s ⊢
  refine ⟨_, ∅, _, 1, subset_rfl, Int.natAbs_pos.2 c0, ⟨one_pos, le_trans (hMap_9.natAbsLePow_3 hF) (expIdentity_5 hX), expIdentity_5 hX,
    (Finset.card_singleton _).trans_le (expIdentity_5 hX)⟩, fun ψ h => Finset.mem_singleton.1 h ▸ ⟨Int.cast_ne_zero.2 c0,
    s⟩, by simp, fun a => ⟨x, ⟨(·.elim0), fun _ h _ => h, fun L _ j ι h => .inl ⟨by simp, h⟩,
      fun L _ _ j 𝒪 z A k ψ h => k.primrecGtUnpair ψ h 0 fun O o => ?_⟩, (·.elim0)⟩⟩
  rw [Finset.mem_singleton.1 h, map_intCast, pow_zero]
  exact monicEqZero_2 (k.submoduleMatrix O o) (Int.natAbs_pos.2 c0) (Int.dvd_natAbs.2 dvd_rfl)

theorem mvPolynomialInProof_975 (hX : ContainsSpecialLinearImpl X) (toExtInProof : n + 1 ≤ X) (l : E 1 (E 5 X) ≤ Y) (ih : ∀ (x : Fin n → K) (Φ : Finset K), AlgebraicIndependent ℚ x →
    Φ.card ≤ E 1 (E 5 X) → (∀ φ ∈ Φ, φ ≠ 0 ∧ subringInProof_5 x φ (E 1 (E 5 X))) → CardSubringCondition x Φ Y) {x : Fin (n + 1) → K} (hx : AlgebraicIndependent ℚ x)
    (F : MvPolynomial (Fin (n + 1)) ℤ) (subfieldInProof_4 : F ≠ 0) (hF : hMap_9.matrixInProof_9 F X) : CardSubringCondition x {mvPolynomialInProof_8 x F} (E 1 (E 1 (E 1 (E 1 Y)))) := by
  classical
  obtain ⟨x', P, y, N, S, μ, ν, k, inlInr_2, ⟨n1, n2Impl, toNNRealSubmodule⟩, hSumLeSumIdentity, a2, a3, hP', hA, hS, d0, d2, e⟩ := mvPolynomialEqProd_12 hx subfieldInProof_4 hX toExtInProof hF
  have d1 := Int.natCast_dvd_natCast.2 d0
  have hP := fun p h => (hP' p h).imp_right subringInProof_5.inrFIff
  have analyticAtInProof := rBound 5 X
  have h5 := hX.E 5
  generalize E 5 X = Z at *
  have ZY := (rBound 1 Z).trans l
  have hY := h5.mono ZY
  have l1 := rBound 1 Y
  have l2Impl := rBound 1 (E 1 Y)
  have expLeNorm := rBound 1 (E 1 (E 1 Y))
  have logLeMul := rBound 1 (E 1 (E 1 (E 1 Y)))
  have az : ∀ b, subringInProof_5 x' b Y → subringInProof_5 x b (E 1 Y) := fun b h => h.algebraicIndependentEqZero hY (by rw [Fintype.card_fin]; omega) fun i => (hSumLeSumIdentity i).mono ZY
  have i1Impl : AlgebraicIndependent ℚ x' := by
    obtain ⟨T, rfl, h⟩ := elimIdentity_39 y x'
    obtain ⟨b, c⟩ := (h (· ∈ subringInProof_12 T)).1 (aMembershipSubringMembershipMem T)
    exact (algebraicIndependent_9 hx (hA (subringInProof_12 T) c b (by simpa using subringMembership_4 T (N : ℚ)⁻¹))).comp _ (Fin.succ_injective n)
  obtain ⟨Ψ, B, N', A₁, sub, hRBound_3, ⟨A0Impl, z1Impl, z2Impl, powMemAddSubmonoid⟩, hΨ, hB, H⟩ := ih x' ((Finset.image₂ (· - ·) P P).erase 0) i1Impl
    (Finset.card_erase_le.trans ((Finset.card_image₂_le _ _ _).trans (expIdentity_5 h5)))
    fun d h => ⟨Finset.ne_of_mem_erase h, by
      obtain ⟨p, m, q, m', e⟩ := Finset.mem_image₂.1 (Finset.mem_of_mem_erase h)
      rw [← e, ← sub_sub_sub_cancel_right p q y]
      exact (hP' p m).2.intermediateFieldGt h5 (hP' q m').2⟩
  have differentiableOnGtEval : ∀ p ∈ P, ∀ q ∈ P, p = q ∨ p - q ∈ Ψ := fun p m q m' => (eq_or_ne p q).imp_right fun ne =>
    sub (Finset.mem_erase.2 ⟨sub_ne_zero.2 ne, Finset.mem_image₂_of_mem m m'⟩)
  obtain ⟨Ω, elimAlgebraMap_11, cs⟩ : ∃ Ω : Finset K, Ω.card ≤ P.card + Ψ.card + 1 ∧ ∀ p : K → Prop, (∀ ψ ∈ Ω, p ψ) ↔ p (mvPolynomialInProof_8 x F) ∧ (∀ ψ ∈ P, p ψ) ∧ ∀ ψ ∈ Ψ, p ψ :=
    ⟨insert (mvPolynomialInProof_8 x F) (P ∪ Ψ), (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (Finset.card_union_le _ _)), fun p => by rw [Finset.forall_mem_insert, Finset.forall_mem_union]⟩
  obtain ⟨s0, s1, s2⟩ := (cs (· ∈ Ω)).1 fun _ => id
  have nonUnitalSubalgebra := mul_pos inlInr_2 hRBound_3
  have μ1 : μ ≤ E 1 (E 1 (E 1 Y)) := (Nat.le_of_dvd inlInr_2 d0).trans (by omega)
  have u0 := mul_pos (pow_pos A0Impl (hMap_9.rtImpl Y)) A0Impl
  have u1 : A₁ ^ hMap_9.rtImpl Y * A₁ ≤ E 1 Y := expIdentity_5 hY
  have primrecGtUnpair := u1.trans (l2Impl.trans expLeNorm)
  have wittVector : N * N' ≤ E 1 Y := expIdentity_5 hY
  have u4 : P.card + Ψ.card + 1 ≤ E 1 Y := expIdentity_5 hY
  have h3 := ((hY.E 1).E 1).E 1
  refine ⟨Ω, B, _, (A₁ ^ hMap_9.rtImpl Y * A₁) ^ hMap_9.rtImpl (E 1 (E 1 (E 1 Y))) * μ, Finset.singleton_subset_iff.2 s0, nonUnitalSubalgebra,
    ⟨mul_pos (pow_pos u0 _) (Nat.pos_of_dvd_of_pos d0 inlInr_2), by omega, expIdentity_5 h3, by omega⟩, (cs _).2 ⟨⟨(subfieldClosureSubfield hx).evalIffFilter subfieldInProof_4,
      (adjoinIffIdeal hX hF).mono (by omega)⟩, fun p m => (hP' p m).imp_right fun h => by
        simpa using ((az _ (h.mono ZY)).natDegreeNeEval (hY.E 1) (a2.mono (by omega)) 1 (-1) (expIdentity_5 hY) (expIdentity_5 hY)).mono logLeMul,
      fun ψ m => (hΨ ψ m).imp_right fun h => (az ψ h).mono (by omega)⟩, fun b h => (az b (hB b h)).mono (by omega), fun a => ?_⟩
  obtain ⟨t, mapDomainEqDegree, smImpl⟩ := H a
  obtain ⟨p, mp, valuationBound⟩ := P.exists_max_image a ⟨y, a3⟩
  obtain ⟨T, T1, hT⟩ := elimIdentity_39 p t
  have sz : ∀ i, subringInProof_5 T (((A₁ ^ hMap_9.rtImpl Y * A₁) ^ hMap_9.rtImpl (E 1 (E 1 (E 1 Y))) * μ : ℕ) * x i) (E 1 (E 1 (E 1 (E 1 Y)))) := fun i => by
    replace smImpl := fun i => (smImpl i).supportEqAlgebraMap (T' := T) Fin.succ (congrFun T1)
    have q := mulIdentityCard _ _ K T x' _ Y A₁ hY (by rw [Fintype.card_fin]; omega) A0Impl z2Impl smImpl ((hP' p mp).2.mono ZY)
    rw [Nat.cast_mul, Nat.cast_pow, mul_assoc]
    refine mulIdentityCard _ _ K T _ _ _ _ h3 (by rw [Fintype.card_option, Fintype.card_fin]; omega) u0 primrecGtUnpair (Option.forall.2 ⟨?_, fun i => ?_⟩)
      ((toNNRealSubmodule i).mono (by omega))
    · convert ((hT (subringInProof_5 T · (E 1 Y))).1 (subringInProof_151 (hY.E 1))).1.natDegreeNeEval (hY.E 1) q (A₁ ^ hMap_9.rtImpl Y * A₁ : ℕ) A₁ u1 (z2Impl.trans l1) using 1
      simp only [Option.elim]; push_cast; ring
    · convert ((smImpl i).up 1).natDegreeNeEval (hY.E 1) q (A₁ ^ hMap_9.rtImpl Y : ℕ) 0 ((Nat.le_mul_of_pos_right _ A0Impl).trans u1) (Nat.zero_le _) using 1
      simp only [Option.elim]; push_cast; ring
  refine ⟨T, ⟨(hT (· ∈ Ω)).2 ⟨s1 p mp, fun i => s2 _ (mapDomainEqDegree.mem i)⟩, fun O o h => ?_, fun L _ j ι h => ?_, fun L _ _ j 𝒪 z A c => ?_⟩, sz⟩
  · obtain ⟨o, o'⟩ := (hT (· ∈ O)).1 o
    have := mapDomainEqDegree.int O o' (aMembership_23 h nonUnitalSubalgebra (dvd_mul_left _ _))
    exact hA O.toSubring this ((subalgebraInclusion_2 (S := O.toSubring) (aMemO.1 (hP p mp).2 O this)).1 o)
      (aMembership_23 (A := O) h nonUnitalSubalgebra (dvd_mul_right _ _))
  · obtain ⟨h, h'⟩ := (hT fun b => ι (j b) = j b).1 h
    refine (mapDomainEqDegree.oneLtLog L j ι h').imp (fun ⟨f1, f2⟩ => ?_) fun ⟨ψ, m, ψ', m', h⟩ => ⟨ψ, s2 _ m, ψ', s2 _ m', h⟩
    have f3Impl : ∀ q ∈ P, ι (j q) = j q := fun q m => (differentiableOnGtEval q m p mp).elim (fun e => by rw [e, h]) fun d =>
      (subalgebraInclusion_2 (S := ((ι : L →+* L).comp j).eqLocus j) (f1 _ d)).2 h
    have f4 := hA (((ι : L →+* L).comp j).eqLocus j) f2 (f3Impl y a3) (show ι (j _) = j _ by simp)
    exact ⟨(cs fun ψ => ι (j ψ) = j ψ).2 ⟨aevalMemAdjoin _ f4 F, f3Impl, f1⟩, f4⟩
  have M := mapDomainEqDegree.ord L j 𝒪 z A (c.mono nonUnitalSubalgebra (dvd_mul_left _ _) (fun i => ⟨i.succ, (congrFun T1 i).symm⟩) s2)
  have hImpRight : ∀ q ∈ P, ProjectiveVarietiesCondition j 𝒪 z (a q) q := fun q m => c.u1 q (s1 q m) fun O o => by
    have l := ((hT fun b => O.valuation (j b) ≤ O.valuation z ^ a b).1 (c.t1 O o)).1.trans
      (pow_le_pow_of_le_one zero_le (c.z1Impl O o) (valuationBound q m))
    obtain e | d := differentiableOnGtEval q m p mp
    · rwa [← e] at l
    have := O.valuation.map_add_le ((M _ d O o).trans_le (pow_le_pow_of_le_one zero_le (c.z1Impl O o)
      (c.wittVector q (s1 q m) p (s1 p mp) (s2 _ d) (valuationBound q m)))) l
    rwa [← map_add, sub_add_cancel] at this
  refine (cs fun ψ => ProjectiveVarietiesCondition j 𝒪 z (a ψ) ψ).2 ⟨c.primrecGtUnpair _ s0 (S.map a).sum fun O o => ?_, hImpRight, M⟩
  have h := aMembership_23 (c.submoduleMatrix O o) nonUnitalSubalgebra (dvd_mul_right _ _)
  have := congrArg (fun b => O.valuation (j b)) e
  simp only [map_mul, map_pow, map_intCast, monicEqZero_2 h inlInr_2 d1, monicEqZero_2 h inlInr_2 d2, one_pow, one_mul] at this
  exact this.trans (sumProd_2 S (fun q m => hImpRight q (hS q m)) O o)

theorem containsSpecialLinearAlgebraic (n : ℕ) : ∀ (X : ℕ), ContainsSpecialLinearImpl X → n ≤ X → ∀ (x : Fin n → K) (Φ : Finset K), AlgebraicIndependent ℚ x → Φ.card ≤ X →
    (∀ φ ∈ Φ, φ ≠ 0 ∧ subringInProof_5 x φ X) → CardSubringCondition x Φ (E (13 * n + 4) X) := by
  induction n with
  | zero => exact fun X hX _ x _ _ c h => by simpa only [addIdentity_3] using subfieldHcoordEach hX le_rfl (mvPolynomialInProof_819 ((hX.E 1).E 1) x) c h
  | succ n ih =>
    intro X hX l x Φ i c h
    have h2 := (hX.E 1).E 1
    have l2Impl := l.trans ((rBound 1 X).trans (rBound 1 _))
    have := subfieldHcoordEach hX (by simp only [addIdentity_3]; exact monotoneNatOfLeSuccXBoundLe (by omega) X) (mvPolynomialInProof_975 h2 l2Impl (rBound _ _) (ih _ ((h2.E 5).E 1)
      ((Nat.le_of_succ_le l2Impl).trans ((rBound 5 _).trans (rBound 1 _)))) i) c h
    simp only [addIdentity_3] at this
    convert this using 2
    omega

theorem _root_.PureShimuraBounds.IdealMvPolynomialCondition_6.mono : PureShimuraBounds.IdealMvPolynomialCondition_6.CharZeroIsAlgClosedCondition_44 := by
  intro n K _ _ _ x Φ X Y hX toExtInProof l hx actionInProof_14 hΦ
  classical
  obtain ⟨Ψ, B, N, A₁, sub, inlInr_2, ⟨A0Impl, z1Impl, z2Impl, powMemAddSubmonoid⟩, hΨ, hB, H⟩ := containsSpecialLinearAlgebraic n X hX toExtInProof x Φ hx actionInProof_14 hΦ
  have hZImpl := ContainsSpecialLinearImpl.E hX (13 * n + 4)
  have hInlEqBy_3 := toExtInProof.trans (rBound (13 * n + 4) X)
  replace l : E 1 (E 1 (E 1 (E (13 * n + 4) X))) ≤ Y := le_trans (by simp only [addIdentity_3]; exact monotoneNatOfLeSuccXBoundLe (by omega) X) l
  generalize E (13 * n + 4) X = Z at *
  have l2Impl := (rBound 1 _).trans l
  have l1 := (rBound 1 _).trans l2Impl
  have analyticAtInProof := (rBound 1 _).trans l1
  obtain ⟨M, mulBoundInProof_3⟩ : ∃ M, M = A₁ ^ hMap_9.rtImpl Z := ⟨_, rfl⟩
  have isLeftIsRight : 0 < N * M := mulBoundInProof_3 ▸ mul_pos inlInr_2 (pow_pos A0Impl _)
  refine ⟨Ψ, _, (E 1 (E 1 Z)).factorial, sub, isLeftIsRight, Nat.factorial_pos _, mulBoundInProof_3 ▸ le_trans (expIdentity_5 hZImpl) l1, le_trans (expIdentity_5 ((hZImpl.E 1).E 1)) l,
    powMemAddSubmonoid.trans analyticAtInProof, fun ψ m => (hΨ ψ m).imp_right (·.mono analyticAtInProof), fun a => (H a).imp fun t ⟨mapDomainEqDegree, smImpl⟩ => ?_⟩
  have aMembership : ∀ b ∈ subringInProof_15 x, b ∈ subringInProof_12 t := fun b h => aMemO_2.2 fun O o r => aMemO.1 h O (mapDomainEqDegree.int O o (by simpa using r (N : ℚ)⁻¹))
  have sz : ∀ b ∈ Ψ ∪ B, subringInProof_5 t ((N * M : ℕ) * b) (E 1 (E 1 Z)) := fun b h => by
    rw [Nat.cast_mul, mul_assoc, mulBoundInProof_3, Nat.cast_pow]
    exact ((subringInProof_168 hZImpl z1Impl).up 1).mul (hZImpl.E 1) (mulIdentityCard _ _ K t x b Z A₁ hZImpl ((Fintype.card_fin n).trans_le hInlEqBy_3) A0Impl z2Impl smImpl
      ((Finset.mem_union.1 h).elim (fun h => (hΨ b h).2) (hB b)))
  have az := fun b h => (sz b h).inrFIff
  have hMemUnionLeftIdentity_3 := fun ψ m => az ψ (Finset.mem_union_left _ m)
  refine ⟨⟨algebraicIndependent_9 hx fun i => aMembership _ (subringMembership_6 x i), mapDomainEqDegree.mem, hMemUnionLeftIdentity_3, fun L _ _ _ j => ?_⟩, fun ψ m => (sz ψ (Finset.mem_union_left _ m)).mono l2Impl⟩
  have he : ∀ ι : L ≃+* L, (∀ i, ι (j (t i)) = j (t i)) → ∀ ψ ∈ Ψ, (ι ^ (E 1 (E 1 Z)).factorial) (j ψ) = j ψ := fun ι h ψ m => by
    obtain ⟨s, s0, -, hs⟩ := existsCardSubring (sz ψ (Finset.mem_union_left _ m))
    have := mapsToIdentity (s.image j) (fun i => Finset.mem_image.2 (hs L j (ι ^ i) fun k => powEqU_2 (h k) i)) (Finset.card_image_le.trans s0)
    rw [map_mul j, map_natCast j, map_mul, map_natCast] at this
    exact mul_left_cancel₀ (Nat.cast_ne_zero.2 isLeftIsRight.ne') this
  refine ⟨fun ι h => ⟨he ι h, (mapDomainEqDegree.oneLtLog L j ι h).imp And.left fun ⟨ψ, m, ψ', m', b, hb, e⟩ => ⟨ψ, m, ψ', m', _,
    az b (Finset.mem_union_right _ hb), by rw [map_mul j, map_natCast, mul_left_comm, e]⟩⟩,
    fun σ _ T i₀ f W q V A E' hT subalgebraInProof_4 hf hq q0 q1Impl hN ha O o ψ m => ?_⟩
  rw [pow_mul, ← map_pow]
  exact mapDomainEqDegree.ord L j _ _ A ((ofRealIdentity algebraicIndependent isAlgebraicFieldIntermediateField hT (Nat.factorial_pos _) subalgebraInProof_4 hMemUnionLeftIdentity_3 he hf hq q0 q1Impl hN ha).mono isLeftIsRight (dvd_mul_right _ _)
    (fun i => ⟨i, rfl⟩) subset_rfl) ψ m O o

end PureShimura.H.IsPrimeMvPolynomialCondition
