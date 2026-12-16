import P.ShafarevichVarieties.EffectiveSzpiroAndCount.HeightTransfer
import P.ShafarevichVarieties.EffectiveSzpiroAndCount.BlUnits
set_option autoImplicit false

namespace SmoothHypersurfaces.EffectiveFormImpl
open MvPolynomial NumberField IsDedekindDomain

theorem szpiro_3.ackBound (fromBlocksIdentity : SmoothHypersurfacesEffectiveForm) (c : ℕ) {c₁ r b b' P : ℕ} {D : ℝ} (r1 : 1 ≤ r) (D1 : 1 ≤ D) (b0Impl : 0 < b) (hValuePos_42 : 0 < b') (P0 : 0 < P)
    (h : (b : ℝ) ≤ valuationLePow c₁ r D) (h' : (b' : ℝ) ≤ valuationLePow c₁ r D) : ∃ H : ℝ, 1 ≤ H ∧ valuationLePow c r ((b * b' * P : ℕ) * D) ≤ H ∧
      r * Real.log H ≤ (2 * r) ^ (c + c + (c₁ + c₁) + 4) * (1 + Real.log P + Real.log D) := by
  have colIdentityMemValuationSubring : (1 : ℝ) ≤ P := Nat.one_le_cast.2 P0
  have injectiveNeSubmatrix : 1 ≤ P * D := one_le_mul_of_one_le_of_one_le colIdentityMemValuationSubring D1
  have ge : ∀ k, P * D ≤ valuationLePow k r (P * D) := fun k => (fromBlocksIdentity k 0 r r 0 _ 0 r1 injectiveNeSubmatrix).1
  have mu : ∀ k k', valuationLePow k r (P * D) * valuationLePow k' r (P * D) ≤ valuationLePow (k + k' + 1) r (P * D) := fun k k' => (fromBlocksIdentity k k' r r 0 _ 0 r1 injectiveNeSubmatrix).2.2.2.1
  have m : valuationLePow c₁ r D ≤ valuationLePow c₁ r (P * D) := (fromBlocksIdentity c₁ c₁ r r 0 D _ r1 D1).2.2.1 le_rfl le_rfl (le_mul_of_one_le_left (by linarith) colIdentityMemValuationSubring)
  have a1 : (b : ℝ) * b' ≤ valuationLePow (c₁ + c₁ + 1) r (P * D) :=
    (mul_le_mul (h.trans m) (h'.trans m) b'.cast_nonneg (b.cast_nonneg.trans (h.trans m))).trans (mu _ _)
  have a2 : ((b * b' * P : ℕ) : ℝ) * D ≤ valuationLePow (c₁ + c₁ + 1 + 0 + 1) r (P * D) := by
    rw [Nat.cast_mul, Nat.cast_mul, mul_assoc]
    exact (mul_le_mul a1 (ge 0) (by linarith) (by linarith [ge (c₁ + c₁ + 1)])).trans (mu _ _)
  have submoduleMatrix : 1 ≤ ((b * b' * P : ℕ) : ℝ) * D := one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.2 (Nat.mul_pos (Nat.mul_pos b0Impl hValuePos_42) P0)) D1
  refine ⟨valuationLePow (c * (1 + 1) + (c₁ + c₁ + 1 + 0 + 1) + 1) r (P * D), injectiveNeSubmatrix.trans (ge _), ((fromBlocksIdentity c c r r 0 _ _ r1 submoduleMatrix).2.2.1 le_rfl le_rfl a2).trans
    ((fromBlocksIdentity c _ r r 1 _ 0 r1 injectiveNeSubmatrix).2.2.2.2.2.2.1 (one_mul r).ge).1, (fromBlocksIdentity _ 0 r r 0 _ 0 r1 injectiveNeSubmatrix).2.2.2.2.2.2.2.2.trans_eq ?_⟩
  rw [Real.log_mul (by linarith) (by linarith), ← add_assoc (1 : ℝ), show c * (1 + 1) + (c₁ + c₁ + 1 + 0 + 1) + 1 + 1 = c + c + (c₁ + c₁) + 4 by ring]

theorem szpiro_4 : PrimrecFactorialCondition → SmoothHypersurfacesEffectiveForm → SmoothHypersurfacesCondition → MvPolynomialIsHomogeneousCondition_3 → ValuationSubringMvPolynomial_4 → CharZeroValuationSubringCondition → NumberFieldExpCondition → NumberFieldHeightOneSpectrum_24 → FinrankDiscrCondition → SzpiroImpl := by
  classical
  intro matrixInProof_23 matrixMeasure el constantCoeffEqAdd gi ilImpl sh ⟨cg, neBotIffMemIff, existsCastSubmatrix⟩ ⟨cm, km, measureInProof_2⟩
  have ad := fun {f g : ℕ → ℕ} (h : Computable f) (h' : Computable g) => ((matrixInProof_23 f g).2 h h').1
  refine ⟨fun σ => cm σ + cm σ + (cg σ + cg σ) + 4, ad (ad (ad km km) (ad neBotIffMemIff neBotIffMemIff)) (.const 4), fun n d d3 K _ _ S F hF grImpl => ?_⟩
  obtain ⟨e⟩ := el n d
  have g1 := existsCastSubmatrix (n + d) n (Nat.le_add_right n d)
  have g2 := existsCastSubmatrix (n + d) 1 (by omega)
  have hc := measureInProof_2 (n + d) n (Nat.le_add_right n d) d (Nat.le_add_left d n) d3
  obtain ⟨P0, D1, memOfValuationLeOne⟩ := SubgroupEqDivIffTheory.idealEqLog S
  obtain ⟨i1Impl, i2Impl⟩ := ilImpl.2 K
  have d0 : (d : K) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  obtain ⟨v₀, n0⟩ : ∃ v, v ∉ S := by_contra fun h => by
    obtain ⟨k, q⟩ := (ilImpl.1 K _ ((∏ w ∈ S, Ideal.absNorm w.asIdeal + 1 : ℕ) : K)⁻¹ P0).1 fun O o => by
      obtain rfl | ⟨v, rfl⟩ := i1Impl O
      · exact ValuationSubring.mem_top _
      · exact (i2Impl S v (not_not.1 (not_exists.1 h v)) o).elim
    exact P0.ne' (SubgroupEqDivIffTheory.cardGt_5 q)
  have powEqMul_8 : C ((1 : Kˣ) : K) * subst (1 : GL (Fin n) K).val F = F := by rw [Units.val_one, Units.val_one, C_1, one_mul, (constantCoeffEqAdd n K F).1]
  have smImpl : ∀ (α : Kˣ) (γ : GL (Fin n) K), IsSmoothForm (C (α : K) * subst γ.val F) := fun α γ => by
    obtain ⟨a, g, G, q, s⟩ := grImpl v₀ n0
    rw [SubgroupEqDivIffTheory.gramEqDet constantCoeffEqAdd F a α g γ, ← q]
    exact SubgroupEqDivIffTheory.castInProof_11 (Units.isUnit _) ((constantCoeffEqAdd n K _).2.2.2.2.1 _ (((constantCoeffEqAdd n _ G).2.2.2.2.2.1 K _).2.2.2.2 s))
  obtain ⟨l, nlImpl⟩ := e.ne K F d0 hF (powEqMul_8 ▸ smImpl 1 1)
  obtain ⟨S₀, h₀⟩ := SubgroupEqDivIffTheory.existsMvPolynomialAeval (insert (val F (e.φ l)) (insert (val F (e.φ l))⁻¹ (insert (d : K)⁻¹ (insert 0 (F.support.image F.coeff)))))
  have ch : ∀ v : HeightOneSpectrum (𝓞 K), ∃ (a : Kˣ) (g : GL (Fin n) K), (v ∉ S₀ → a = 1 ∧ g = 1) ∧
      (v ∉ S → MvPolynomialSubtypeCondition (v.valuation K).valuationSubring (C (a : K) * subst g.val F)) := fun v => by
    by_cases m : v ∈ S₀
    · by_cases m' : v ∈ S
      · exact ⟨1, 1, fun _ => ⟨rfl, rfl⟩, fun h => (h m').elim⟩
      · obtain ⟨a, g, h⟩ := grImpl v m'
        exact ⟨a, g, fun h => (h m).elim, fun _ => h⟩
    · have k := h₀ v m
      simp only [Finset.forall_mem_insert, Finset.forall_mem_image] at k
      refine ⟨1, 1, fun _ => ⟨rfl, rfl⟩, fun _ => ?_⟩
      rw [powEqMul_8]
      exact (gi n d e K _ F hF (SubgroupEqDivIffTheory.mvPolynomialIdentity _ d0 (natCast_mem _ d) k.2.2.1)).2 ⟨fun α => (em (α ∈ F.support)).elim (fun h => k.2.2.2.2 h)
        fun h => (notMem_support_iff.1 h).symm ▸ k.2.2.2.1, l, SubgroupEqDivIffTheory.mvPolynomialIdentity _ nlImpl k.1 k.2.1⟩
  choose a g oneMemPow powBoundInProof using ch
  obtain ⟨s, hs⟩ := SubgroupEqDivIffTheory.submoduleMemSubring K
  obtain ⟨γ, b, b0Impl, fromBlocksIdentity, hb⟩ := g1 K S₀ g fun v m => (oneMemPow v m).2
  obtain ⟨γ', b', hValuePos_42, bl', hb'⟩ := g2 K S₀ (fun v => s (a v)) fun v m => (congrArg s (oneMemPow v m).1).trans (map_one s)
  obtain ⟨α, hα⟩ := hs γ'
  have hG : (C (α : K) * subst γ.val F).IsHomogeneous d := ((constantCoeffEqAdd n K F).2.2.1 _ d hF).C_mul _
  obtain ⟨h, hh⟩ := hc K (b * b' * ∏ w ∈ S, Ideal.absNorm w.asIdeal) _ (Nat.mul_pos (Nat.mul_pos b0Impl hValuePos_42) P0) hG fun O o => by
    obtain rfl | ⟨v, rfl⟩ := i1Impl O
    · have t : ∀ x : K, x ≠ 0 → (⊤ : ValuationSubring K).valuation x = 1 := fun x z =>
        SubgroupEqDivIffTheory.mvPolynomialIdentity _ z (ValuationSubring.mem_top _) (ValuationSubring.mem_top _)
      exact (gi n d e K _ _ hG (t _ d0)).2 ⟨fun _ => ValuationSubring.mem_top _, (e.ne K _ d0 hG (smImpl α γ)).imp fun _ => t _⟩
    obtain ⟨u, wittVector⟩ := SubgroupEqDivIffTheory.cardEqAlgebraMap _ o
    obtain ⟨u1, primrecGtUnpair⟩ := SubgroupEqDivIffTheory.cardEqAlgebraMap _ u
    have mm := fun x => (Valuation.mem_valuationSubring_iff (v.valuation K) x).2
    have w := hb' v 0 0
    simp only [(hα (a v)).1, (hα (a v)).2] at w
    rw [SubgroupEqDivIffTheory.gramEqDet constantCoeffEqAdd F (a v) α (g v) γ]
    refine SubgroupEqDivIffTheory.move constantCoeffEqAdd _ (SubgroupEqDivIffTheory.mvPolynomialIdentity _ (Units.ne_zero _) (mm _ w.1) (SubgroupEqDivIffTheory.addIdentity_21 _ primrecGtUnpair (mm _ w.2))) (fun i j => ⟨mm _ (hb v i j).1, ?_⟩) (powBoundInProof v fun m => i2Impl S v m wittVector)
    rw [mul_inv_rev, inv_inv]
    exact SubgroupEqDivIffTheory.addIdentity_21 _ u1 (mm _ (hb v i j).2)
  obtain ⟨H, H1, H2, H3Impl⟩ := szpiro_3.ackBound matrixMeasure (cm (n + d)) Module.finrank_pos D1 b0Impl hValuePos_42 P0 fromBlocksIdentity bl'
  refine ⟨α, γ * h, fun β => ?_⟩
  have y := (sh K _).2.1 H H1 ⟨(hh β).1, fun ι => ((hh β).2 ι).trans H2⟩
  rw [SubgroupEqDivIffTheory.mulIdentity_596, (constantCoeffEqAdd n K F).2.1] at y
  rw [cond, ← memOfValuationLeOne]
  exact y.trans H3Impl

end SmoothHypersurfaces.EffectiveFormImpl
