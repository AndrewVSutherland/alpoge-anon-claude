import P.VojtaSharpForm.GermDepthBounds.TowerConditionTowerCondition
import P.VojtaSharpForm.GermDepthBounds.Factorial
import P.VojtaSharpForm.GermDepthBounds.TowerConditionTowerConditionEquations

namespace Arithmetic.V.SharpForm
open MvPolynomial NumberField Module Height Arithmetic.V.EffectiveForm TowerConditionTowerCondition
open Fintype (card)
open Arithmetic.WittVectorMethod.NumberFieldSide (MatrixDerivationCondition)

namespace TowerConditionTowerCondition

theorem boundedDegreeRename {σ τ : Type} {f : σ → τ} (hf : Function.Injective f) {b : ℕ}
    {P : MvPolynomial σ ℤ} (h : Bounded b P) : Bounded b (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans h.1, ?_⟩
  rw [support_rename_of_injective hf,
    Finset.sum_image fun _ _ _ _ h => Finsupp.mapDomain_injective hf h]
  simpa only [coeff_rename_mapDomain f hf] using h.2

theorem boundedDegree {σ : Type} {b b' : ℕ} {P : MvPolynomial σ ℤ} (h : b ≤ b') (hP : Bounded b P) :
    Bounded b' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

theorem exceptionalInProof {σ F : Type} [CommRing F] {b b' : ℕ} {t : σ → F} (h : b ≤ b')
    (ht : Exceptional b t) : Exceptional b' t :=
  let ⟨H, h0, hb, hz⟩ := ht
  ⟨H, h0, boundedDegree h hb, hz⟩

end TowerConditionTowerCondition

theorem logHcard : TowerConditionTowerCondition := by
  intro hreg fIdentity isAbovePlace_4 hDepPos_3 hdiag g σ ν _ _ _ _ ρ hcard hρ F _ _ hdegImpl x v htan
  by_cases hex : Exceptional (towerInProof_2 g) (x ∘ .inl)
  · exact .inl hex
  right
  have hσ : card σ ≤ g := (Nat.le_add_right _ _).trans (Fintype.card_sum (α := σ) (β := ν) ▸ hcard)
  have hν : card ν ≤ g := (Nat.le_add_left _ _).trans (Fintype.card_sum (α := σ) (β := ν) ▸ hcard)
  obtain ⟨germInProof_17, hs₀, -⟩ := fIdentity.2
  have : IsEmpty (Fin germInProof_17.s) := by rw [hs₀]; infer_instance
  have finsuppSingle_53 : ∀ i, MatrixDerivationCondition 2 (size (g + 1)) (equations (π := Empty) ρ i) := by
    rintro (t | l)
    · exact ⟨by simp [equations], by simp [equations, Arithmetic.WittVectorMethod.NumberFieldSide.supportCoeff]⟩
    · exact sizeInProof_2 (by norm_num) le_rfl ((Nat.le_succ g).trans (sizeBound_3 _))
        (boundedDegreeRename Sum.inr_injective (hρ l))
  obtain ⟨𝒢, ε, c, e, hc, -, hT, hCBound_4⟩ := isAbovePlace_4 ℚ F germInProof_17 (g + 1) 2 (g + 1) Empty (σ ⊕ ν) Empty.elim
    (Finset.univ.image Sum.inl) (equations ρ) x (by omega) le_rfl le_rfl
    (by rw [Fintype.card_empty, zero_add]; exact hcard.trans (Nat.le_succ g |>.trans Nat.lt_two_pow_self.le))
    (fun k => k.elim) finsuppSingle_53 (univGtEquations htan _)
  let ψ : σ → Fin 𝒢.s := fun s => e (.inr ⟨.inl s, Finset.mem_image_of_mem _ (Finset.mem_univ s)⟩)
  have hψ : Function.Bijective ψ := by
    refine ⟨fun s t h => ?_, fun b => ?_⟩
    · simpa using e.injective h
    · rcases hb : e.symm b with k | ⟨i, hi⟩
      · exact isEmptyElim k
      · obtain ⟨s, -, rfl⟩ := Finset.mem_image.mp hi
        exact ⟨s, by rw [← e.apply_symm_apply b, hb]⟩
  let φ : Fin 𝒢.s → σ := (Equiv.ofBijective ψ hψ).symm
  have hψφ : ∀ b, ψ (φ b) = b := (Equiv.ofBijective ψ hψ).apply_symm_apply
  have hAlgebraMapIdentity_140 : ∀ b, 𝒢.T b = c (.inl (φ b)) := fun b =>
    (congrArg 𝒢.T (hψφ b).symm).trans (hT _)
  have hφ : Function.Injective φ := (Equiv.ofBijective ψ hψ).symm.injective
  have hs : 𝒢.s ≤ g + 1 := by
    have := Fintype.card_congr (Equiv.ofBijective ψ hψ)
    rw [Fintype.card_fin] at this
    omega
  have hCNotMemAdjoin : ∀ l, c l ∈ 𝒢.z.A := fun l => (hc l).1.1
  have hx : x = 𝒢.z.val ∘ c := funext fun l => (hc l).2.symm
  have hxq : ∀ q, aeval x q = 𝒢.z.val (aeval c q) := fun q => by
    rw [hx, (mvPolynomialIdentity_3 𝒢.z c hCNotMemAdjoin q).2]
  have pNat_3 : 𝒢.IntermediateFieldValMaskMaskData (g + 1) 2 (g + 1 + dimInProof (g + 1) 1) 2 := by
    refine ⟨hs, by omega, le_rfl, fun H hH hHImpl hzeroImpl => hex ⟨rename φ H, fun h0 => hH ?_, ?_, ?_⟩⟩
    · exact rename_injective φ hφ (h0.trans (map_zero _).symm)
    · exact boundedDegree (sizeLeTower_3 g) (boundedDegreeRename hφ (b := size (factorialInProof_23 g)) hHImpl)
    · have hfunImpl : (x ∘ Sum.inl) ∘ φ = 𝒢.z.val ∘ 𝒢.T := funext fun b => by simp [hAlgebraMapIdentity_140, hx]
      rw [aeval_rename, hfunImpl]
      exact hzeroImpl
  have hR := hreg F 𝒢 (g + 1) 2 (g + 1 + dimInProof (g + 1) 1)
  have transcendentalAlgebraMap_9 := hR.2.1 le_rfl
  have hDrestrict : ∀ b l, 𝒢.D b (c l) ∈ 𝒢.z.A := fun b l =>
    (hR.2.2.2.2.2.1 (c l) (𝒢.D b) pNat_3 (hc l).1 fun i => transcendentalAlgebraMap_9.1.2 b i).1
  have hrel : ∀ l : ν, ∃ P : MvPolynomial (Option (Fin 𝒢.s)) ℤ, MatrixDerivationCondition 2 (size (factorialInProof_23 g)) P ∧
      aeval (fun o => o.elim (c (.inr l)) 𝒢.T) P = 0 ∧
      aeval (fun o => 𝒢.z.val (o.elim (c (.inr l)) 𝒢.T)) (pderiv none P) ≠ 0 := fun l =>
    (hDepPos_3 F 𝒢 (Fin 𝒢.s) 𝒢.T).2 (g + 1) 2 (g + 1 + dimInProof (g + 1) 1) (c (.inr l)) pNat_3 𝒢.basis.1
      transcendentalAlgebraMap_9.2 (hc _).1 fun d hd => by rw [hR.2.2.1 d]; simp [hd]
  choose P hchainInProof_3 hAevalAevalIdentity_3 hchainInProof_2 using hrel
  let R : ν → MvPolynomial (Option σ) ℤ := fun l => rename (Option.map φ) (P l)
  have hmapImpl : Function.Injective (Option.map φ) := Option.map_injective hφ
  have hcR : ∀ l, aeval c (dualNumber_3 R l) = 0 := fun l => by
    have hf : c ∘ ((fun o : Option σ => o.elim (Sum.inr l : σ ⊕ ν) Sum.inl) ∘ Option.map φ) =
        fun o => o.elim (c (.inr l)) 𝒢.T := by
      funext o
      cases o with
      | none => rfl
      | some b => simp [hAlgebraMapIdentity_140]
    simp only [dualNumber_3, R, rename_rename, aeval_rename, hf]
    exact hAevalAevalIdentity_3 l
  have hz : ∀ l, aeval x (dualNumber_3 R l) = 0 := fun l => by rw [hxq, hcR, valueEqZero_2]
  have hAevalGtElim_2 : ∀ l, aeval (x ∘ fun o : Option σ => o.elim (.inr l) .inl) (pderiv none (R l)) ≠ 0 := by
    intro l
    have e1 : pderiv none (R l) = rename (Option.map φ) (pderiv none (P l)) := pderiv_rename hmapImpl none (P l)
    have hf : (x ∘ fun o : Option σ => o.elim (Sum.inr l : σ ⊕ ν) Sum.inl) ∘ Option.map φ =
        fun o => 𝒢.z.val (o.elim (c (.inr l)) 𝒢.T) := by
      funext o
      cases o with
      | none => simp [hx]
      | some b => simp [hAlgebraMapIdentity_140, hx]
    rw [e1, aeval_rename, hf]
    exact hchainInProof_2 l
  have aevalPderiv_4 : ∀ s l, ∑ k, v s k * aeval x (pderiv k (dualNumber_3 R l)) = 0 := by
    intro s l
    have hAevalEqAlgebraMap_3 : ∀ q : MvPolynomial (σ ⊕ ν) ℤ, aeval c q = 0 →
        ∑ k, 𝒢.z.val (𝒢.D (ψ s) (c k)) * aeval x (pderiv k q) = 0 := fun q hq => by
      have h := aevalIdentity_385 𝒢.z (𝒢.D (ψ s)) c hCNotMemAdjoin (fun k => hDrestrict _ k) q
      rw [hq, map_zero, valueEqZero_2, ← hx] at h
      exact h.symm
    have hw : (fun k => 𝒢.z.val (𝒢.D (ψ s) (c k))) = v s := by
      refine wIdentity_25 htan s _ (fun t => ?_) (fun j => hAevalEqAlgebraMap_3 _ ?_)
      · have h1 : c (.inl t) = 𝒢.T (ψ t) :=
          (hT ⟨.inl t, Finset.mem_image_of_mem _ (Finset.mem_univ t)⟩).symm
        simp only [h1, 𝒢.dual, hψ.1.eq_iff]
        split_ifs <;> simp [valuationEqOne, valueEqZero_2]
      · have h := hCBound_4 (.inr j) (by simp)
        simpa [equations, aeval_rename] using h
    have h := hAevalEqAlgebraMap_3 _ (hcR l)
    simpa only [congrFun hw] using h
  have hTangentIdentity : TangentImpl (dualNumber_3 R) x v := tangentDualNumber R x v hz hAevalGtElim_2 htan.2.2.1 aevalPderiv_4
  have hRb : ∀ l, Bounded (2 ^ 2 ^ factorialInProof_23 g) (R l) := fun l => boundedDegreeRename hmapImpl (hchainInProof_3 l)
  have hν' : card ν ≤ 2 ^ 2 ^ factorialInProof_23 g := hν.trans (lLtSize g).le
  rcases hdiag g (2 ^ factorialInProof_23 g) σ ν R hσ hν' hRb F x v hTangentIdentity with hexc | hbound
  · exact absurd (exceptionalInProof (towerBoundInProof_11 hdegImpl) hexc) hex
  intro a b ha hb
  have h := hbound a b ha hb
  dsimp only at h
  have hβ : (g : ℝ) + 1 ≤ 2 ^ 2 ^ factorialInProof_23 g := by
    have h' : g + 1 ≤ 2 ^ 2 ^ factorialInProof_23 g := lLtSize g
    exact_mod_cast h'
  have hinv : (1 / 2 ^ 2 ^ factorialInProof_23 g : ℝ) ≤ 1 / ((g : ℝ) + 1) :=
    one_div_le_one_div_of_le (Nat.cast_add_one_pos g) hβ
  have hValueNonneg_75 : 0 ≤ ∑ i, logHeight₁ (x (.inl i)) := Finset.sum_nonneg fun _ _ => zero_le_logHeight₁ _
  have hLogHeightEqSumNonneg : 0 ≤ ∑ j, logHeight₁ (x (.inr j)) := Finset.sum_nonneg fun _ _ => zero_le_logHeight₁ _
  have h1 : (1 / 2 ^ 2 ^ factorialInProof_23 g : ℝ) * ∑ i, logHeight₁ (x (.inl i)) ≤
      1 / ((g : ℝ) + 1) * ∑ l, logHeight₁ (x l) := by
    rw [Fintype.sum_sum_type]
    calc (1 / 2 ^ 2 ^ factorialInProof_23 g : ℝ) * ∑ i, logHeight₁ (x (.inl i))
        ≤ 1 / ((g : ℝ) + 1) * ∑ i, logHeight₁ (x (.inl i)) := mul_le_mul_of_nonneg_right hinv hValueNonneg_75
      _ ≤ 1 / ((g : ℝ) + 1) * (∑ i, logHeight₁ (x (.inl i)) + ∑ j, logHeight₁ (x (.inr j))) :=
        mul_le_mul_of_nonneg_left (by linarith) (one_div_pos.mpr (Nat.cast_add_one_pos g)).le
  have h2 : (towerInProof (g + finrank ℚ F) (2 ^ factorialInProof_23 g) : ℝ) ≤ towerInProof_2 g := by
    exact_mod_cast towerBoundInProof_11 hdegImpl
  linarith

end Arithmetic.V.SharpForm
