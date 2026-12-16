import P.DiophantineApplications.DirectionalValuations.Local

noncomputable section

namespace Arithmetic.FourTermEighthPowers

open Classical Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs IntermediateField

namespace subalgebraElim_2

theorem primrecSuccEqZero : primrecSucc (0 : Γ) = 0 := by simp [primrecSucc]

theorem primrecSuccEqOfLex (u : Multiplicative (ℝ ×ₗ ℤ)) :
    primrecSucc (u : Γ) = -(ofLex (Multiplicative.toAdd u)).2 := by
  simp [primrecSucc]

theorem normRightCongrRight : primrecSucc (1 : Γ) = 0 := by
  rw [← WithZero.coe_one, primrecSuccEqOfLex]; simp

theorem primrecSuccIdentity (x y : Γ) (hx : x ≠ 0) (hy : y ≠ 0) : primrecSucc (x * y) = primrecSucc x + primrecSucc y := by
  obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨v, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [← WithZero.coe_mul, primrecSuccEqOfLex, primrecSuccEqOfLex, primrecSuccEqOfLex, toAdd_mul]
  simp only [ofLex_add, Prod.snd_add]
  ring

theorem primrecSuccIdentity_4 (x : Γ) : primrecSucc x⁻¹ = -primrecSucc x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [primrecSuccEqZero]
  obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  rw [← WithZero.coe_inv, primrecSuccEqOfLex, primrecSuccEqOfLex, toAdd_inv]
  simp only [ofLex_neg, Prod.snd_neg]

theorem mulEqInter_2 {x y : Γ} (hx : 0 ≤ primrecSucc x) (hy : 0 ≤ primrecSucc y) : 0 ≤ primrecSucc (x * y) := by
  rcases eq_or_ne x 0 with rfl | h1
  · simp [primrecSuccEqZero]
  rcases eq_or_ne y 0 with rfl | h2
  · simp [primrecSuccEqZero]
  rw [primrecSuccIdentity _ _ h1 h2]; omega

theorem unfoldMapMul_2 {x y : Γ} (hx : primrecSucc x = 0) (hy : primrecSucc y = 0) : primrecSucc (x * y) = 0 := by
  rcases eq_or_ne x 0 with rfl | h1
  · simp [primrecSuccEqZero]
  rcases eq_or_ne y 0 with rfl | h2
  · simp [primrecSuccEqZero]
  rw [primrecSuccIdentity _ _ h1 h2]; omega

theorem primrecSuccNonneg_70 {x y : Γ} (hx : 0 ≤ primrecSucc x) (hy : primrecSucc y = 0) : 0 ≤ primrecSucc (x / y) := by
  rw [div_eq_mul_inv]; exact mulEqInter_2 hx (by rw [primrecSuccIdentity_4, hy]; simp)

theorem divEqMulInvSucc {x y : Γ} (hx : primrecSucc x = 0) (hy : primrecSucc y = 0) : primrecSucc (x / y) = 0 := by
  rw [div_eq_mul_inv]; exact unfoldMapMul_2 hx (by rw [primrecSuccIdentity_4, hy]; simp)

theorem primrecSuccNonneg {x : Γ} (hx : 0 ≤ primrecSucc x) (n : ℕ) : 0 ≤ primrecSucc (x ^ n) := by
  induction n with
  | zero => simp [normRightCongrRight]
  | succ n ih => rw [pow_succ]; exact mulEqInter_2 ih hx

theorem succPowSucc_15 {x : Γ} (hx : primrecSucc x = 0) (n : ℕ) : primrecSucc (x ^ n) = 0 := by
  induction n with
  | zero => simp [normRightCongrRight]
  | succ n ih => rw [pow_succ]; exact unfoldMapMul_2 ih hx

theorem primrecSuccNonneg_10 {x y : Γ} (hx : 0 ≤ primrecSucc x) (hy : 0 ≤ primrecSucc y) : 0 ≤ primrecSucc (max x y) := by
  rcases max_choice x y with h | h <;> rw [h] <;> assumption

theorem maxInProof_69 {x y : Γ} (hx : primrecSucc x = 0) (hy : primrecSucc y = 0) : primrecSucc (max x y) = 0 := by
  rcases max_choice x y with h | h <;> rw [h] <;> assumption

theorem primrecSuccNonneg_15 {ι : Type*} (s : Finset ι) (f : ι → Γ) (h : ∀ i, 0 ≤ primrecSucc (f i)) :
    0 ≤ primrecSucc (s.sup f) :=
  Finset.sup_induction (p := fun γ => 0 ≤ primrecSucc γ) (by show 0 ≤ primrecSucc 0; rw [primrecSuccEqZero])
    (fun _ h1 _ h2 => primrecSuccNonneg_10 h1 h2) (fun i _ => h i)

theorem supInProof_3 {ι : Type*} (s : Finset ι) (f : ι → Γ) (h : ∀ i, primrecSucc (f i) = 0) :
    primrecSucc (s.sup f) = 0 :=
  Finset.sup_induction (p := fun γ => primrecSucc γ = 0) (by show primrecSucc 0 = 0; rw [primrecSuccEqZero])
    (fun _ h1 _ h2 => maxInProof_69 h1 h2) (fun i _ => h i)

theorem primrecSuccNonneg_56 {x : Γ} (h : primrecSucc x = 0) : 0 ≤ primrecSucc x := h.ge


section alg
variable {K F : Type} [Field K] [Field F] [Algebra K F]

def U (R : Subalgebra K F) (g : F) : Prop := g ∈ R ∧ g⁻¹ ∈ R

variable {R : Subalgebra K F}

theorem mulMemMulInv {x y : F} (hx : U R x) (hy : U R y) : U R (x * y) :=
  ⟨mul_mem hx.1 hy.1, by rw [mul_inv]; exact mul_mem hx.2 hy.2⟩

theorem invInv {x : F} (hx : U R x) : U R x⁻¹ := ⟨hx.2, by rw [inv_inv]; exact hx.1⟩

theorem divEqMulInvInvInv {x y : F} (hx : U R x) (hy : U R y) : U R (x / y) := by
  rw [div_eq_mul_inv]; exact mulMemMulInv hx (invInv hy)

theorem powMemInvPow {x : F} (hx : U R x) (n : ℕ) : U R (x ^ n) :=
  ⟨pow_mem hx.1 n, by rw [← inv_pow]; exact pow_mem hx.2 n⟩

theorem smulNegNegZero {x : F} (hx : U R x) : U R (-x) :=
  ⟨neg_mem hx.1, by rw [inv_neg]; exact neg_mem hx.2⟩

theorem algebraMapInProof_97 (c : K) : U R (algebraMap K F c) :=
  ⟨R.algebraMap_mem c, by rw [← map_inv₀]; exact R.algebraMap_mem _⟩

theorem algebraMapMemMapOfNat : U R (2 : F) := by
  have := algebraMapInProof_97 (R := R) (2 : K); rwa [map_ofNat] at this

theorem rMembership_16 : (4 : F) ∈ R := by
  have := R.algebraMap_mem (4 : K); rwa [map_ofNat] at this

theorem rMembership_13 {x y : F} (hx : x ∈ R) (hy : U R y) : x / y ∈ R := by
  rw [div_eq_mul_inv]; exact mul_mem hx hy.2

theorem xMemR_3 {x : F} (hx : U R x) : x ∈ R := hx.1

theorem univMembership (M : Matrix (Fin 3) (Fin 3) F) (h : ∀ i j, M i j ∈ R) : M.det ∈ R := by
  rw [Matrix.det_fin_three]
  apply_rules (maxDepth := 400) [sub_mem, add_mem, mul_mem]

variable (D : Derivation K F F) (δ : F → F) (hD : ∀ g ∈ R, D g ∈ R) (hδ : ∀ g ∈ R, δ g ∈ R)
include hD

theorem inrIdentity_6 {b : Fin 4 → F} (hb : ∀ i, b i ∈ R) (i j : Fin 4) : coordinateWronskian D b i j ∈ R :=
  sub_mem (mul_mem (hb i) (hD _ (hb j))) (mul_mem (hb j) (hD _ (hb i)))

include hδ

theorem divEqMulInvMulMemMem {b : Fin 4 → F} (hb : ∀ i, b i ∈ R) (k : Fin 4) : scaledDifferentialMinor D δ b k ∈ R := by
  unfold scaledDifferentialMinor deletedCoordinateMinor
  refine mul_mem rMembership_16 (univMembership _ fun i j => ?_)
  simp only [Matrix.of_apply]
  fin_cases j
  · simpa using hb _
  · simpa using hD _ (hb _)
  · simpa using hδ _ (hb _)

theorem rMembership_23 {b : Fin 4 → F} (hb : ∀ i, U R (b i)) (hbe : U R (eighthPowerDifference b)) : equivPermLam_2 D δ b ∈ R := by
  unfold equivPermLam_2 lam symbol
  have hm : ∀ i, b i ∈ R := fun i => (hb i).1
  apply_rules (maxDepth := 400)
    [mul_mem, sub_mem, rMembership_13, inrIdentity_6, hD, hδ, xMemR_3, mulMemMulInv, divEqMulInvInvInv, powMemInvPow, algebraMapMemMapOfNat]

theorem equivPermMemR_2 {b : Fin 4 → F} (hb : ∀ i, U R (b i)) : equivPerm_6 D δ b ∈ R := by
  unfold equivPerm_6
  have hm : ∀ i, b i ∈ R := fun i => (hb i).1
  have hmi : ∀ k, scaledDifferentialMinor D δ b k ∈ R := divEqMulInvMulMemMem D δ hD hδ hm
  have hplImpl : ∀ i j, coordinateWronskian D b i j ∈ R := inrIdentity_6 D hD hm
  apply_rules (maxDepth := 400) [hmi, hplImpl, mul_mem, add_mem, pow_mem, rMembership_13, powMemInvPow]

theorem equivPermMemR {b : Fin 4 → F} (hb : ∀ i, U R (b i)) : equivPerm_8 D δ b ∈ R := by
  unfold equivPerm_8 eighthPowerDifference
  have hm : ∀ i, b i ∈ R := fun i => (hb i).1
  have hmi : ∀ k, scaledDifferentialMinor D δ b k ∈ R := divEqMulInvMulMemMem D δ hD hδ hm
  have hplImpl : ∀ i j, coordinateWronskian D b i j ∈ R := inrIdentity_6 D hD hm
  apply_rules (maxDepth := 400) [hmi, hplImpl, mul_mem, add_mem, sub_mem, pow_mem, rMembership_13, powMemInvPow]

end alg


section val
variable {K F : Type} [Field K] [Field F] [Algebra K F] {R : Subalgebra K F}
  (D : Derivation K F F) (δ : F → F) (w : Valuation F Γ)
  (hD : ∀ g ∈ R, D g ∈ R) (hδ : ∀ g ∈ R, δ g ∈ R) (hw : ∀ g ∈ R, 0 ≤ primrecSucc (w g))

theorem algebraMapMapOfNat : U R (4 : F) := by
  have := algebraMapInProof_97 (R := R) (4 : K); rwa [map_ofNat] at this

include hw

theorem primrecSuccEqZero_25 {g : F} (hg : U R g) : primrecSucc (w g) = 0 := by
  have h1 := hw g hg.1
  have h2 := hw _ hg.2
  rw [map_inv₀, primrecSuccIdentity_4] at h2
  omega

theorem primrecSuccEqZero_84 {b : Fin 4 → F} (hb : ∀ i, U R (b i)) : primrecSucc (maxCoordinateValuation w b) = 0 :=
  supInProof_3 _ _ fun i => primrecSuccEqZero_25 w hw (hb i)

theorem primrecSuccEqZero_58 {b : Fin 4 → F} (hb : ∀ i, U R (b i)) : primrecSucc (firstPairValuationRatio w b) = 0 :=
  divEqMulInvSucc (maxInProof_69 (primrecSuccEqZero_25 w hw (hb 0)) (primrecSuccEqZero_25 w hw (hb 1))) (primrecSuccEqZero_84 w hw hb)

theorem primrecSuccEqZero_171 {b : Fin 4 → F} (hb : ∀ i, U R (b i)) (hbe : U R (eighthPowerDifference b)) : primrecSucc (eighthPowerGapRatio w b) = 0 :=
  divEqMulInvSucc (primrecSuccEqZero_25 w hw hbe) (succPowSucc_15 (primrecSuccEqZero_84 w hw hb) 8)

include hD

theorem primrecSuccNonneg_47 {b : Fin 4 → F} (hb : ∀ i, U R (b i)) : 0 ≤ primrecSucc (maxWronskianRatio D w b) :=
  primrecSuccNonneg_70 (primrecSuccNonneg_15 _ _ fun _ => hw _ (inrIdentity_6 D hD (fun i => (hb i).1) _ _)) (succPowSucc_15 (primrecSuccEqZero_84 w hw hb) 2)

theorem primrecSuccNonneg_45 {b : Fin 4 → F} (hb : ∀ i, U R (b i)) : 0 ≤ primrecSucc (pairedWronskianRatio D w b) :=
  primrecSuccNonneg_70 (primrecSuccNonneg_10 (hw _ (inrIdentity_6 D hD (fun i => (hb i).1) _ _))
    (hw _ (inrIdentity_6 D hD (fun i => (hb i).1) _ _))) (succPowSucc_15 (primrecSuccEqZero_84 w hw hb) 2)

theorem primrecSuccNonneg_42 {b : Fin 4 → F} (hb : ∀ i, U R (b i)) : 0 ≤ primrecSucc (firstWronskianRatio D w b) :=
  primrecSuccNonneg_70 (hw _ (inrIdentity_6 D hD (fun i => (hb i).1) _ _)) (succPowSucc_15 (primrecSuccEqZero_84 w hw hb) 2)

include hδ

theorem primrecSuccNonneg_68 {b : Fin 4 → F} (hb : ∀ i, U R (b i)) (k : Fin 4) : 0 ≤ primrecSucc (scaledMinorValuationRatio D w δ b k) :=
  primrecSuccNonneg_70 (hw _ (divEqMulInvMulMemMem D δ hD hδ (fun i => (hb i).1) k)) (succPowSucc_15 (primrecSuccEqZero_84 w hw hb) 3)

theorem primrecSuccNonneg_39 {b : Fin 4 → F} (hb : ∀ i, U R (b i)) : 0 ≤ primrecSucc (maxScaledMinorRatio D w δ b) :=
  primrecSuccNonneg_15 _ _ fun k => primrecSuccNonneg_68 D δ w hD hδ hw hb k

theorem primrecSuccNonneg_44 {b : Fin 4 → F} (hb : ∀ i, U R (b i)) (hbe : U R (eighthPowerDifference b)) :
    0 ≤ primrecSucc (maxNonnegative_3 D w δ b) := by
  unfold maxNonnegative_3 weightedWronskianRatio
  have hn := primrecSuccNonneg_45 D w hD hw hb
  have he := primrecSuccNonneg_47 D w hD hw hb
  have hm := primrecSuccEqZero_58 w hw hb
  have hnb := primrecSuccEqZero_171 w hw hb hbe
  refine primrecSuccNonneg_10 (primrecSuccNonneg_10 (primrecSuccNonneg (mulEqInter_2 hn he) 2) (primrecSuccNonneg_70 (mulEqInter_2 (primrecSuccNonneg he 4) (primrecSuccNonneg (primrecSuccNonneg_56 hnb) 2))
    (unfoldMapMul_2 (succPowSucc_15 hm 4) (maxInProof_69 hnb (unfoldMapMul_2 (primrecSuccEqZero_25 w hw algebraMapMapOfNat) (succPowSucc_15 hm 8)))))) ?_
  split_ifs
  · exact primrecSuccNonneg (hw _ (rMembership_23 D δ hD hδ hb hbe)) 2
  · rw [primrecSuccEqZero]

theorem primrecSuccNonneg_23 {b : Fin 4 → F} (hb : ∀ i, U R (b i)) : 0 ≤ primrecSucc (derivativeInProof_2 D w δ b) := by
  unfold derivativeInProof_2
  refine mulEqInter_2 (primrecSuccNonneg_56 (primrecSuccEqZero_84 w hw hb)) ?_
  have hb' : ∀ i, U R (![b 0, b 2, b 1, b 3] i) := by
    intro i; fin_cases i <;> simp <;> exact hb _
  split_ifs
  · exact hw _ (equivPermMemR_2 D δ hD hδ hb)
  · exact hw _ (equivPermMemR D δ hD hδ hb)
  · exact hw _ (equivPermMemR D δ hD hδ hb')

omit hD hδ hw in
theorem finCasesInProof_11 {b : Fin 4 → F} (hb : ∀ i, U R (b i)) (k i : Fin 4) : U R (equivPermLam k b i) := by
  fin_cases k <;> fin_cases i <;> simp [equivPermLam, existsFrameFlat] <;> exact hb _

theorem primrecSuccNonneg_35 {b : Fin 4 → F} (hb : ∀ i, U R (b i)) : 0 ≤ primrecSucc (univSup_4 D w δ b) :=
  primrecSuccNonneg_15 _ _ fun k => primrecSuccNonneg_23 D δ w hD hδ hw (finCasesInProof_11 hb k)

theorem primrecSuccNonneg_61 {b : Fin 4 → F} (hb : ∀ i, U R (b i)) : 0 ≤ primrecSucc (maxNonnegativeNonnegative D w δ b) := by
  unfold maxNonnegativeNonnegative
  split_ifs
  · exact mulEqInter_2 (primrecSuccNonneg_45 D w hD hw hb) (primrecSuccNonneg_47 D w hD hw hb)
  · exact primrecSuccNonneg_35 D δ w hD hδ hw hb

end val

section valuationConditionIff
variable {K F : Type} [Field K] [Field F] [Algebra K F] {R : Subalgebra K F}

theorem finCasesInProof_8 {a : Fin 4 → F} {ζ : F} (ha : ∀ i, U R (a i)) (hζ : U R ζ) (q : Fin 3 × Bool)
    (i : Fin 4) : U R (subMemSubmodule a ζ q i) := by
  rcases q with ⟨j, s⟩
  fin_cases j <;> cases s <;> fin_cases i <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat] <;>
    first | exact ha _ | exact mulMemMulInv hζ (ha _)

theorem equivPerm_45 (D : Derivation K F F) {a : Fin 4 → F} {ζ : F} (hA : ∀ g ∈ algebraMapIdentity D a, U R g)
    (hζ : ζ ^ 8 = -1) (q : Fin 3 × Bool) : U R (eighthPowerDifference (subMemSubmodule a ζ q)) := by
  rcases q with ⟨j, s⟩
  fin_cases j <;> cases s <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat, eighthPowerDifference, mul_pow, hζ] <;>
    first | exact hA _ ⟨_, _, Or.inr (Or.inr (Or.inl rfl))⟩ | exact hA _ ⟨_, _, Or.inr (Or.inl rfl)⟩

end valuationConditionIff

end subalgebraElim_2

theorem subalgebraElim_2 : ForAllDataValuationIdentityCondition := by
  intro K F _ _ _ _ _ D S a z X hz _ d B hB transcendentalAlgebraMap_9
  obtain ⟨R, hAlgebraMapMemO, hR⟩ := transcendentalAlgebraMap_9
  have hD : ∀ g ∈ R, D g ∈ R := fun g hg => (hR g hg).1
  have hδ : ∀ g ∈ R, S.δ d g ∈ R := fun g hg => (hR g hg).2.1
  have hw : ∀ g ∈ R, 0 ≤ primrecSucc (S.w d g) := fun g hg => (hR g hg).2.2
  have hA : ∀ g ∈ algebraMapIdentity D a, subalgebraElim_2.U R g := fun g hg => hAlgebraMapMemO g (hB hg)
  have ha : ∀ i, subalgebraElim_2.U R (a i) := fun i => hA _ ⟨i, i, Or.inl rfl⟩
  have hζ : subalgebraElim_2.U R (algebraMap K F z) := subalgebraElim_2.algebraMapInProof_97 z
  have hAlgebraMapEqMapPow_3 : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hc := subalgebraElim_2.finCasesInProof_8 ha hζ
  have hcb := subalgebraElim_2.equivPerm_45 D hA hAlgebraMapEqMapPow_3
  refine ⟨?_, ?_, fun g hg => subalgebraElim_2.primrecSuccEqZero_25 (S.w d) hw (hA g hg)⟩
  · unfold xi2
    split_ifs with h1 h2
    · exact subalgebraElim_2.primrecSuccNonneg_44 D _ _ hD hδ hw (hc _) (hcb _)
    · exact subalgebraElim_2.primrecSuccNonneg (subalgebraElim_2.primrecSuccNonneg_10
        (subalgebraElim_2.mulEqInter_2 (subalgebraElim_2.primrecSuccNonneg_42 D _ hD hw (hc _))
          (subalgebraElim_2.primrecSuccNonneg_47 D _ hD hw ha))
        (subalgebraElim_2.primrecSuccNonneg (subalgebraElim_2.primrecSuccNonneg_68 D _ _ hD hδ hw (hc _) 2) 2)) 2
    · exact subalgebraElim_2.primrecSuccNonneg (subalgebraElim_2.primrecSuccNonneg_10 (subalgebraElim_2.primrecSuccNonneg_47 D _ hD hw ha)
        (subalgebraElim_2.primrecSuccNonneg_39 D _ _ hD hδ hw ha)) 4
  · unfold padicIntIffValuation
    split_ifs with h1 h2
    · exact subalgebraElim_2.primrecSuccNonneg_61 D _ _ hD hδ hw (hc _)
    · exact subalgebraElim_2.primrecSuccNonneg_35 D _ _ hD hδ hw (hc _)
    · exact subalgebraElim_2.primrecSuccNonneg_35 D _ _ hD hδ hw ha

end Arithmetic.FourTermEighthPowers
