module

public import P.SmallPlaneModels.WittVectorCoeffs.ArithmeticCondition

@[expose] public section

namespace Arithmetic.CurveReduction.RootParFinrankBoundJacData

open Polynomial

private def levelSubmodule {k A : Type} [CommRing k] [CommRing A] [Algebra k A]
    (F : LevelSubmoduleMonoLevelData k A) (h : Monotone (submoduleInProof_121 F) ∧ (1 : A[X]) ∈ submoduleInProof_121 F 0 ∧
      ∀ (m n : ℕ) (G H : A[X]), G ∈ submoduleInProof_121 F m → H ∈ submoduleInProof_121 F n →
        G * H ∈ submoduleInProof_121 F (m + n)) : LevelSubmoduleMonoLevelData k A[X] where
  level := submoduleInProof_121 F
  mono := h.1
  one_mem := h.2.1
  mul_mem := h.2.2 _ _ _ _

private theorem prodIdentity_118 {A α : Type} [CommRing A] (f : α → List A) (l : List α) :
    prodInProof_2 (l.flatMap f) = (l.map fun x => prodInProof_2 (f x)).prod := by
  induction l with
  | nil => simp [prodInProof_2]
  | cons x l ih => simp_all [prodInProof_2]

private theorem prodIdentity_111 {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (L : List A) :
    (prodInProof_2 L).map f = prodInProof_2 (L.map f) := by
  simp [prodInProof_2, Polynomial.map_list_prod, Function.comp_def]

private theorem coeffIdentity_99 {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
    (x y : WittVector p R) : (x - y).coeff 0 = x.coeff 0 - y.coeff 0 := by
  rw [eq_sub_iff_add_eq, ← WittVector.add_coeff_zero, sub_add_cancel]

private theorem valueNeZero_481 {ι k : Type} [DecidableEq ι] [Field k]
    (r : ι × ι × ι × ι → k) (T : Finset ι) (i j l : ι) : arithmeticInProof_53 r T i j l ≠ 0 := by
  unfold arithmeticInProof_53
  split_ifs
  · exact X_sub_C_ne_zero _
  · intro h
    simpa using congrArg (coeff · 0) h

theorem hbasicHprod : LevelConditionMonotoneCondition := by
  intro redInProof_15 _ hWittVectorIdentity_2 hfil hbasicHprod_3 hbasic hprodImpl hpowImpl hbasicHprod_2 hsplit hIsIntegralMvPolynomial hchart p _ k _ _ ι _ _ Ω F
    a K _ _ t H res ub Q n hinj hres hQ hubImpl hL hG
  have hp : p.Prime := Fact.out
  set r := Fintype.card ι
  set N := n + (20 * r ^ 2 + 3) * p
  obtain ⟨hmono, -, hmul⟩ := hbasicHprod_3 k (Ω → k) F
  have hC := (hbasic k (Ω → k) F).2.1
  let submoduleSubmodule_2 := levelSubmodule F (hbasicHprod_3 k (Ω → k) F)
  have hSubmoduleEqBy_70 : depInProof_6 p (X - 1 : (Ω → k)[X]) 1 ∈ submoduleInProof_121 F p := by
    have h := (hbasic k (Ω → k) F).2.2.1 p _ ((redInProof_15 p hp ℤ).2.2.2.2 1 1)
    rwa [← coe_mapRingHom, (redInProof_15 p hp ℤ[X]).1, coe_mapRingHom, Polynomial.map_sub, map_X,
      map_C, map_one, C_1] at h
  have cross : ∀ (T A' : Finset ι) (i j : ι), A' ⊆ T → EtaleCoordinates Q T i j → OrderDualCondition Q T A' i j →
      (fun ω => ub ω * ∑ l ∈ A', res ω ((a l ω).coeff 0)
        (H ω * aeval (t ω) (coeffDep p (a j ω) - coeffDep p (a i ω)))) ∈ F.level N := by
    intro T A' i j hA hch hap
    obtain ⟨G, hPolynomialDvdG, hGeq⟩ := hG T i j hch
    obtain ⟨hij, hiTImpl, -, hinImpl, hout⟩ := hch
    let submoduleValuationSubring : ι × ι × ι × ι → Ω → k := fun q ω => arithmeticInProof_24 (fun l => (a l ω).coeff 0) q
    let β : ι → Ω → k := fun l => submoduleValuationSubring (l, i, j, i)
    let P : (Ω → k)[X] := ∏ l ∈ A', (X - C (β l))
    let ToRToRIdentityCondition : (Ω → k)[X] := ∏ l ∈ A'ᶜ, arithmeticInProof_53 submoduleValuationSubring T i j l
    let ν : ι → Ω → k := fun l =>
      ∏ l' ∈ A'ᶜ, if l' ∈ T then submoduleValuationSubring (j, i, l, l') else submoduleValuationSubring (l', i, l', l)
    let ev : Ω → (Ω → k) →+* k := fun ω => Pi.evalRingHom (fun _ => k) ω
    have hArithmeticIdentity_32 : ∀ ω l, (arithmeticInProof_53 submoduleValuationSubring T i j l).map (ev ω) =
        arithmeticInProof_53 (arithmeticInProof_24 fun l => (a l ω).coeff 0) T i j l :=
      fun ω l => (hchart ι).1 _ _ (ev ω) submoduleValuationSubring T i j l
    have hβ : ∀ l ∈ A', β l ∈ F.level 1 := fun l hl => hQ _ (hinImpl l (hA hl))
    have hQp : ToRToRIdentityCondition ∈ submoduleInProof_121 F (2 * r) := by
      have h := (hfil k (Ω → k)[X] submoduleSubmodule_2).2.2 ι A'ᶜ _ (fun _ => 2)
        (fun l _ => (hchart ι).2.2.2 k (Ω → k) F submoduleValuationSubring T i j l (fun h => hQ _ (hinImpl l h))
          (fun h => hQ _ (hout l h)))
      refine hmono ?_ h
      simpa [mul_comm] using Finset.card_le_univ A'ᶜ
    have hν : ∀ l ∈ A', ν l ∈ F.level r := by
      intro l hl
      have h := (hfil k (Ω → k) F).2.2 ι A'ᶜ
        (fun l' => if l' ∈ T then submoduleValuationSubring (j, i, l, l') else submoduleValuationSubring (l', i, l', l)) (fun _ => 1)
        (fun l' hl' => by
          rw [Finset.mem_compl] at hl'
          split_ifs with hT
          · exact hQ _ ((hap l hl).1 l' (Finset.mem_sdiff.2 ⟨hT, hl'⟩))
          · exact hQ _ ((hap l hl).2 l' hT))
      refine F.mono ?_ h
      simpa using Finset.card_le_univ A'ᶜ
    have oneLeExpExp : ∀ l ∈ A', ν l * ToRToRIdentityCondition.eval (β l) = 1 := by
      intro l hl
      funext ω
      change ν l ω * ev ω (ToRToRIdentityCondition.eval (β l)) = 1
      rw [← eval_map_apply, Polynomial.map_prod, eval_prod]
      simp only [ν, Finset.prod_apply, ← Finset.prod_mul_distrib]
      refine Finset.prod_eq_one fun l' hl' => ?_
      rw [Finset.mem_compl] at hl'
      rw [hArithmeticIdentity_32, mul_comm, apply_ite (fun f : Ω → k => f ω)]
      exact (hchart ι).2.1 k _ T i j l l' (hinj ω) hij hiTImpl (by rintro rfl; exact hl' hl)
    obtain ⟨V, hV, hdvd⟩ := hprodImpl k (Ω → k) F ι A' β ν ToRToRIdentityCondition r (2 * r) r (Finset.card_le_univ _)
      hQp hν oneLeExpExp
    obtain ⟨V', hV', argumentInProof_7⟩ := hpowImpl p k (Ω → k) F P ToRToRIdentityCondition V _ _ hV hQp hdvd
    let W : (Ω → k)[X] :=
      C (fun ω => ub ω * powerSeriesCoeff p (a j ω - a i ω)) + C ub * depInProof_6 p (X - 1) 1
    have hW : W ∈ submoduleInProof_121 F (2 * p) :=
      add_mem (hC _ _ (hL i j hij)) (two_mul p ▸ hmul _ _ _ _ (hC _ _ hubImpl) hSubmoduleEqBy_70)
    let Lst : List (Ω → k) := A'.toList.flatMap fun l => List.replicate (p + 1) (β l)
    have hLevelEqBy_5 : ∀ b ∈ Lst, b ∈ F.level 1 := by
      intro b hb
      obtain ⟨l, hl, hb⟩ := List.mem_flatMap.1 hb
      rw [List.eq_of_mem_replicate hb]
      exact hβ l (Finset.mem_toList.1 hl)
    have hProdEqPow_2 : prodInProof_2 Lst = P ^ (p + 1) := by
      rw [prodIdentity_118, ← Finset.prod_pow, ← Finset.prod_map_toList]
      simp [prodInProof_2, List.map_replicate, List.prod_replicate]
    have hPQ : mvPolynomialWittVector_6 submoduleValuationSubring T i j = P * ToRToRIdentityCondition := by
      rw [mvPolynomialWittVector_6, ← Finset.prod_mul_prod_compl A']
      congr 1
      exact Finset.prod_congr rfl fun l hl => ite_eq_left (hA hl)
    have coeffInProof_52 := hbasicHprod_2.1 k (Ω → k) F Lst (G * W * V') _ hLevelEqBy_5
      (hmul _ _ _ _ (hmul _ _ _ _ hPolynomialDvdG hW) hV')
    have hle : n + 2 * p + 4 * p * (r * (2 * r + r) + 2 * r) ≤ N := by
      have h := Nat.mul_le_mul_right p (Nat.le_mul_self r)
      simp only [N]
      nlinarith [h]
    convert F.mono hle coeffInProof_52 using 1
    funext ω
    have hρ : (a j ω).coeff 0 - (a i ω).coeff 0 ≠ 0 := sub_ne_zero.2 fun h => hij (hinj ω h).symm
    have hR' := hIsIntegralMvPolynomial k (K ω) ι (res ω) (t ω) (hres ω) (fun l => (a l ω).coeff 0) A'
      ((a i ω).coeff 0) _ (hinj ω).injOn hρ
    have hEqOfMemReplicate := hGeq ω
    set ρ := (a j ω).coeff 0 - (a i ω).coeff 0 with hMaxSqrtEqMax
    set x := (t ω - algebraMap k (K ω) ((a i ω).coeff 0)) / algebraMap k (K ω) ρ with hx
    set R' := ρ⁻¹ • ∑ l ∈ A', res ω ((a l ω).coeff 0) with resCoeff
    have hAevalIdentity_198 : aeval (t ω) (coeffDep p (a j ω) - coeffDep p (a i ω)) =
        algebraMap k (K ω) ρ ^ p * (algebraMap k (K ω) (powerSeriesCoeff p (a j ω - a i ω)) +
          aeval x (depInProof_6 p (X - 1 : k[X]) 1)) := by
      have h := hWittVectorIdentity_2 p k (a i ω) (a j ω - a i ω) (by rwa [coeffIdentity_99])
      rw [add_sub_cancel, coeffIdentity_99, ← hMaxSqrtEqMax] at h
      have hxt : aeval (t ω) (C ρ⁻¹ * (X - C ((a i ω).coeff 0))) = x := by
        simp [hx, div_eq_inv_mul, map_inv₀]
      rw [h, map_mul, aeval_C, map_add, aeval_C, aeval_comp, hxt, map_pow]
    have hΛ : mvPolynomialWittVector_6 (arithmeticInProof_24 fun l => (a l ω).coeff 0) T i j =
        P.map (ev ω) * ToRToRIdentityCondition.map (ev ω) := by
      rw [← Polynomial.map_mul, ← hPQ, mvPolynomialWittVector_6, mvPolynomialWittVector_6, Polynomial.map_prod]
      exact Finset.prod_congr rfl fun l _ => (hArithmeticIdentity_32 ω l).symm
    have hAevalDistinct_37 : aeval x (P.map (ev ω)) * aeval x (ToRToRIdentityCondition.map (ev ω)) ≠ 0 := by
      rw [← map_mul, ← hΛ]
      refine fun h => hR'.transcendental ⟨_, ?_, h⟩
      rw [mvPolynomialWittVector_6]
      exact Finset.prod_ne_zero_iff.2 fun l _ => valueNeZero_481 _ T i j l
    obtain ⟨hPNeBot, hQne⟩ := mul_ne_zero_iff.1 hAevalDistinct_37
    have hlowerEq : ∀ c ∈ Lst.map (ev ω),
        c ∈ (fun l => ((a l ω).coeff 0 - (a i ω).coeff 0) / ρ) '' (A' : Set ι) := by
      intro c hc
      obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hc
      obtain ⟨l, hl, hd⟩ := List.mem_flatMap.1 hd
      rw [List.eq_of_mem_replicate hd]
      exact ⟨l, Finset.mem_toList.1 hl, rfl⟩
    have hQLeB : ∀ c ∈ (fun l => ((a l ω).coeff 0 - (a i ω).coeff 0) / ρ) '' (A' : Set ι),
        ((ToRToRIdentityCondition ^ (p + 1)).map (ev ω)).eval c ≠ 0 := by
      rintro _ ⟨l, hl, rfl⟩
      have h : ν l ω * ev ω (ToRToRIdentityCondition.eval (β l)) = 1 := congrFun (oneLeExpExp l hl) ω
      change ((ToRToRIdentityCondition ^ (p + 1)).map (ev ω)).eval (ev ω (β l)) ≠ 0
      rw [eval_map_apply, eval_pow, map_pow]
      exact pow_ne_zero _ (right_ne_zero_of_mul_eq_one h)
    have hProdEqBy_9 : prodInProof_2 (Lst.map (ev ω)) ∣ 1 - V'.map (ev ω) * (ToRToRIdentityCondition ^ (p + 1)).map (ev ω) := by
      rw [← prodIdentity_111, hProdEqPow_2, ← Polynomial.map_mul, ← Polynomial.map_one (ev ω),
        ← Polynomial.map_sub]
      exact Polynomial.map_dvd _ argumentInProof_7
    have hHsplitIdentity_2 := hsplit k (K ω) R' x _ hR' (Lst.map (ev ω)) ((G * W).map (ev ω))
      (V'.map (ev ω)) ((ToRToRIdentityCondition ^ (p + 1)).map (ev ω)) hlowerEq hQLeB hProdEqBy_9
    have hEvalIdentity_53 : evalInProof_5 Lst (G * W * V') ω =
        evalInProof_5 (Lst.map (ev ω)) ((G * W * V').map (ev ω)) :=
      hbasicHprod_2.2 _ _ (ev ω) Lst _
    have hPolynomialEqZero_4 : (depInProof_6 p (X - 1 : (Ω → k)[X]) 1).map (ev ω) = depInProof_6 p (X - 1) 1 := by
      rw [← coe_mapRingHom, (redInProof_15 p hp _).1, map_sub, map_one, coe_mapRingHom, map_X]
    have hWx : aeval x (W.map (ev ω)) = algebraMap k (K ω) (ub ω * powerSeriesCoeff p (a j ω - a i ω)) +
        algebraMap k (K ω) (ub ω) * aeval x (depInProof_6 p (X - 1 : k[X]) 1) := by
      simp only [W, Polynomial.map_add, Polynomial.map_mul, map_C, hPolynomialEqZero_4, map_add, map_mul,
        aeval_C, ev, Pi.evalRingHom_apply]
    have hAlgebraMapIdentity_241 : ∀ Z, R' (algebraMap k (K ω) (ub ω * ρ) * Z) =
        ub ω * ∑ l ∈ A', res ω ((a l ω).coeff 0) Z := by
      intro Z
      rw [← Algebra.smul_def, map_smul]
      simp only [resCoeff, LinearMap.smul_apply, LinearMap.sum_apply, smul_eq_mul]
      field_simp
    rw [hEvalIdentity_53, Polynomial.map_mul, ← hHsplitIdentity_2, ← hAlgebraMapIdentity_241]
    congr 1
    rw [hAevalIdentity_198, Polynomial.map_mul, map_mul (aeval x), hWx, ← prodIdentity_111, hProdEqPow_2,
      Polynomial.map_pow, Polynomial.map_pow, map_pow (aeval x), map_pow (aeval x), ← hEqOfMemReplicate, hΛ,
      map_mul (aeval x)]
    simp only [map_mul, mul_pow]
    field_simp
    ring
  intro T i hT
  induction hT with
  | leaf i =>
    convert (F.level N).zero_mem using 1
    funext ω
    simp
  | @node T A' i j hA _ _ hch hap _ _ ih₁ ih₂ =>
    convert add_mem (add_mem ih₁ ih₂) (cross T A' i j hA hch hap) using 1
    funext ω
    simp only [Pi.add_apply, ← mul_add]
    rw [← Finset.sum_sdiff hA, add_assoc, ← Finset.sum_add_distrib]
    congr 2
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← map_add, ← mul_add, ← map_add, sub_add_sub_cancel]

end Arithmetic.CurveReduction.RootParFinrankBoundJacData
