module
public import P.DiophantineApplications.BoundedHeightCurvePoints.EvalEvalLineCount

@[expose] public section

noncomputable section
namespace Corollaries.IntegralPointsOnCurves
open Polynomial Real Arithmetic.V.EffectiveForm

private theorem hKHT {G K : ℕ → ℕ} {n : ℕ} {J : ℝ} {ι : Type} {T : Finset (ι → ℤ)} (hJImpl : 0 ≤ J)
    (hK : G n ≤ K n) (h : CardExpCondition_2 G n J T) : CardExpCondition_2 K n J T := by
  have hK' : (G n : ℝ) ≤ K n := by exact_mod_cast hK
  rcases h with h | ⟨p, T', hT', hc, hd, hs⟩
  · exact Or.inl (h.trans (mul_le_mul_of_nonneg_right hK' (exp_pos _).le))
  · refine Or.inr ⟨p, T', hT', hc.trans (Nat.mul_le_mul_right _ hK), fun i => (hd i).trans hK, fun x hx => ?_⟩
    obtain ⟨s, hs₁, hs₂⟩ := hs x hx
    exact ⟨s, hs₁.trans (exp_le_exp.2 (mul_le_mul_of_nonneg_right hK' hJImpl)), hs₂⟩

private theorem existsCharZeroIsAlgClosed_6 : ∃ (Ω : Type) (_ : Field Ω) (_ : CharZero Ω) (_ : IsAlgClosed Ω) (a b : Ω),
    AlgebraicIndependent ℚ ![a, b] := by
  let K := FractionRing (MvPolynomial (Fin 2) ℚ)
  let Ω := AlgebraicClosure K
  let ψ : MvPolynomial (Fin 2) ℚ →+* Ω := (algebraMap K Ω).comp (algebraMap (MvPolynomial (Fin 2) ℚ) K)
  let φ : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] Ω := MvPolynomial.aeval fun i => ψ (MvPolynomial.X i)
  have hψ : Function.Injective ψ := (algebraMap K Ω).injective.comp (IsFractionRing.injective _ K)
  have he : φ.toRingHom = ψ := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
    · exact RingHom.congr_fun (Subsingleton.elim (φ.toRingHom.comp MvPolynomial.C) (ψ.comp MvPolynomial.C)) r
    · simp [φ]
  have hφ : Function.Injective φ := fun x y h => hψ (by rw [← he]; exact h)
  have hX := (MvPolynomial.algebraicIndependent_X (Fin 2) ℚ).map' hφ
  refine ⟨Ω, inferInstance, inferInstance, inferInstance, φ (MvPolynomial.X 0), φ (MvPolynomial.X 1), ?_⟩
  convert hX using 1
  funext i; fin_cases i <;> rfl

private theorem aevalIdentity_40 {k : ℕ} {I : Set (MvPolynomial (Fin (k + 2)) ℤ)} (hI : ValFrameCondition I) : ∃ f ∈ I, f ≠ 0 := by
  by_contra! hNeInProof
  obtain ⟨Ω, _, _, _, a, b, hab⟩ := existsCharZeroIsAlgClosed_6
  let u : Fin (k + 2) → Ω := Fin.cons a fun _ => b
  exact hI Ω u (fun f hf => by rw [hNeInProof f hf, map_zero]) a (Algebra.subset_adjoin ⟨0, rfl⟩) b
    (Algebra.subset_adjoin ⟨Fin.succ 0, rfl⟩) hab

private theorem hliftAdjoin {m : ℕ} {I : Set (MvPolynomial (Fin (m + 1)) ℤ)} {I' : Set (MvPolynomial (Fin m) ℤ)}
    (c : Fin m → ℕ) (hI : ValFrameCondition I) (hlift : ∀ (Ω : Type) [Field Ω] [CharZero Ω] (u : Fin m → Ω), IsAlgClosed Ω →
      AevalCondition_5 I' u → ∃ t, AevalCondition_5 I (Fin.cons t fun i => u i + c i * t : Fin (m + 1) → Ω)) : ValFrameCondition I' := by
  intro Ω _ _ _ u hu a ha b hb
  obtain ⟨t, ht⟩ := hlift Ω u inferInstance hu
  have hle : Algebra.adjoin ℚ (Set.range u) ≤
      Algebra.adjoin ℚ (Set.range (Fin.cons t fun i => u i + c i * t : Fin (m + 1) → Ω)) := by
    refine Algebra.adjoin_le (Set.range_subset_iff.2 fun i => ?_)
    have h₁ : u i + c i * t ∈ Algebra.adjoin ℚ (Set.range (Fin.cons t fun i => u i + c i * t : Fin (m + 1) → Ω)) :=
      Algebra.subset_adjoin ⟨i.succ, by simp⟩
    have h₀ : t ∈ Algebra.adjoin ℚ (Set.range (Fin.cons t fun i => u i + c i * t : Fin (m + 1) → Ω)) :=
      Algebra.subset_adjoin ⟨0, by simp⟩
    have hu : u i = (u i + c i * t) - c i * t := by ring
    rw [hu]
    exact Subalgebra.sub_mem _ h₁ (Subalgebra.mul_mem _ (Subalgebra.natCast_mem _ _) h₀)
  exact hI Ω _ ht a (hle ha) b (hle hb)

private theorem mvPolynomialIdentity_605 {σ Ω : Type} [Field Ω] [CharZero Ω] (x : σ → ℤ) (f : MvPolynomial σ ℤ) :
    MvPolynomial.aeval (fun i => (x i : Ω)) f = (MvPolynomial.aeval x f : Ω) := by
  have h := MvPolynomial.aeval_algebraMap_apply Ω x f
  simpa [Function.comp_def] using h

private def mvPolynomialDvdAeval {m : ℕ} (c : Fin m → ℕ) (x : Fin (m + 1) → ℤ) : Fin m → ℤ := fun i => x i.succ - c i * x 0

private theorem xEqY_106 {m : ℕ} (c : Fin m → ℕ) {x y : Fin (m + 1) → ℤ} (h : mvPolynomialDvdAeval c x = mvPolynomialDvdAeval c y)
    (h₀ : x 0 = y 0) : x = y := by
  funext i
  refine Fin.cases h₀ (fun j => ?_) i
  have hj := congr_fun h j
  simp only [mvPolynomialDvdAeval, h₀] at hj
  linarith

private theorem consInProof_26 {m : ℕ} (c : Fin m → ℕ) (x : Fin (m + 1) → ℤ) :
    (Fin.cons (x 0 : ℚ) fun i => ((mvPolynomialDvdAeval c x i : ℤ) : ℚ) + (c i : ℚ) * (x 0 : ℚ) : Fin (m + 1) → ℚ) =
      fun i => (x i : ℚ) := by
  funext i
  refine Fin.cases (by simp) (fun j => ?_) i
  simp [mvPolynomialDvdAeval]

private theorem cardLeImage_4 {m n : ℕ} (c : Fin m → ℕ) (F : (MvPolynomial (Fin m) ℤ)[X]) (a : ℤ) (ha : a ≠ 0)
    (hF : F.leadingCoeff = MvPolynomial.C a) (hn : F.natDegree ≤ n) (T : Finset (Fin (m + 1) → ℤ))
    (hT : ∀ x ∈ T, F.eval₂ (MvPolynomial.aeval fun i => ((mvPolynomialDvdAeval c x i : ℤ) : ℚ)).toRingHom (x 0 : ℚ) = 0) :
    T.card ≤ n * (T.image (mvPolynomialDvdAeval c)).card := by
  classical
  refine Finset.card_le_mul_card_image _ _ fun u _ => ?_
  let φ : MvPolynomial (Fin m) ℤ →+* ℚ := (MvPolynomial.aeval fun i => (u i : ℚ)).toRingHom
  have hlc : φ F.leadingCoeff ≠ 0 := by simp [φ, hF, ha]
  have hQ : F.map φ ≠ 0 := by
    intro h
    have hl := leadingCoeff_map_of_leadingCoeff_ne_zero φ hlc
    rw [h, leadingCoeff_zero] at hl
    exact hlc hl.symm
  have hinj : Set.InjOn (fun x : Fin (m + 1) → ℤ => (x 0 : ℚ)) ({x ∈ T | mvPolynomialDvdAeval c x = u} : Finset _) := by
    intro x hx y hy hxy
    exact xEqY_106 c ((Finset.mem_filter.1 (Finset.mem_coe.1 hx)).2.trans (Finset.mem_filter.1 (Finset.mem_coe.1 hy)).2.symm)
      (Int.cast_injective hxy)
  rw [← Finset.card_image_of_injOn hinj]
  refine (card_le_degree_of_subset_roots fun r hr => ?_).trans
    ((natDegree_map_of_leadingCoeff_ne_zero φ hlc).le.trans hn)
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hr
  obtain ⟨hxTImpl, hxu⟩ := Finset.mem_filter.1 hx
  rw [mem_roots hQ, IsRoot, eval_map]
  have h := hT x hxTImpl
  rw [hxu] at h
  exact h

private theorem mvPolynomialLeB {m D : ℕ} (p : Fin m → ℚ[X]) (hp : ∀ i, (p i).natDegree ≤ D)
    (f : MvPolynomial (Fin m) ℤ) : (MvPolynomial.aeval p f).natDegree ≤ f.totalDegree * D := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  refine natDegree_sum_le_of_forall_le _ _ fun d hd => ?_
  refine (natDegree_mul_le).trans ?_
  rw [show (algebraMap ℤ ℚ[X] (f.coeff d)).natDegree = 0 by simp, zero_add]
  refine (natDegree_prod_le _ _).trans ?_
  calc ∑ i ∈ d.support, (p i ^ d i).natDegree ≤ ∑ i ∈ d.support, d i * D :=
        Finset.sum_le_sum fun i _ => natDegree_pow_le.trans (Nat.mul_le_mul_left _ (hp i))
    _ = (d.sum fun _ e => e) * D := by rw [Finsupp.sum, Finset.sum_mul]
    _ ≤ f.totalDegree * D := Nat.mul_le_mul_right _ (MvPolynomial.le_totalDegree hd)

private theorem polynomialEqEval_5 {m : ℕ} (F : (MvPolynomial (Fin m) ℤ)[X]) (p : Fin m → ℚ[X]) (b s t : ℚ) :
    (F.map (MvPolynomial.aeval p).toRingHom * C (C b)).evalEval s t =
      F.eval₂ (MvPolynomial.aeval fun i => (p i).eval s).toRingHom t * b := by
  have hφ : (evalRingHom s).comp (MvPolynomial.aeval p).toRingHom =
      (MvPolynomial.aeval fun i => (p i).eval s).toRingHom :=
    MvPolynomial.ringHom_ext (fun r : ℤ => by simp) (fun i => by simp)
  simp only [evalEval, eval_mul, eval_C, eval_map]
  rw [← coe_evalRingHom, hom_eval₂, hφ]
  simp

private theorem expBound_79 {n : ℕ} {J : ℝ} (hJImpl : 1 ≤ J) : ((n : ℝ) + 1) * exp J ≤ exp (((n : ℝ) + 2) * J) := by
  have h₁ : (n : ℝ) + 1 ≤ exp (((n : ℝ) + 1) * J) := by
    have := add_one_le_exp (((n : ℝ) + 1) * J)
    nlinarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
  calc ((n : ℝ) + 1) * exp J ≤ exp (((n : ℝ) + 1) * J) * exp J := mul_le_mul_of_nonneg_right h₁ (exp_pos _).le
    _ = exp (((n : ℝ) + 2) * J) := by rw [← exp_add]; ring_nf

private theorem expMembership_10 {G : ℕ → ℕ} (hG : ValuationCondition G) (elim : CharZeroMvPolynomialCondition_15 G) (finsuppEqAdd : MonicDegreeLeCondition_3 G) (k : ℕ) :
    ∀ (n : ℕ) (J h : ℝ) (I : Set (MvPolynomial (Fin (k + 1)) ℤ)) (T : Finset (Fin (k + 1) → ℤ)), k ≤ n → 1 ≤ J →
      0 ≤ h → (∀ f ∈ I, SizedImpl n h f) → ValFrameCondition I → (∀ x ∈ T, (∀ i, |(x i : ℝ)| ≤ exp J) ∧ AevalCondition_5 I x) →
        CardExpCondition_2 G^[6 * k + 1] n J T := by
  induction k with
  | zero =>
    intro n J h I T _ hJImpl _ _ _ hT
    have h₁ : 1 ≤ G^[6 * 0 + 1] n := le_trans (by omega) (hG.addBound_4 n)
    refine Or.inr ⟨fun _ => X, T, subset_rfl, Nat.le_mul_of_pos_left _ h₁, fun _ => by rw [natDegree_X]; exact h₁,
      fun x hx => ⟨x 0, ?_, fun i => ?_⟩⟩
    · exact ((hT x hx).1 0).trans (exp_le_exp.2 (le_mul_of_one_le_left (by linarith) (by exact_mod_cast h₁)))
    · rw [show i = 0 from Fin.ext (by have := i.isLt; omega), eval_X]
  | succ k ih =>
    intro n J h I T hk hJImpl hh heightLeFinrank consValFinOne hT
    rw [show 6 * (k + 1) + 1 = 6 * k + 7 by ring]
    obtain ⟨c, F, a, I', hc, ha, hlc, coreInProof_96, hElimAevalIdentity_2, hElimAevalIdentity, hE⟩ := elim n (k + 1) h I hk hh heightLeFinrank (aevalIdentity_40 consValFinOne)
    have hPowEqMono : ValFrameCondition I' := hliftAdjoin c consValFinOne fun Ω _ _ u => (hE Ω u).2
    have hzeroImpl : ∀ x ∈ T, AevalCondition_5 I' (mvPolynomialDvdAeval c x) ∧
        F.eval₂ (MvPolynomial.aeval fun i => ((mvPolynomialDvdAeval c x i : ℤ) : ℚ)).toRingHom (x 0 : ℚ) = 0 := by
      intro x hx
      have hI : AevalCondition_5 I (Fin.cons (x 0 : ℚ) fun i => ((mvPolynomialDvdAeval c x i : ℤ) : ℚ) + (c i : ℚ) * (x 0 : ℚ) :
          Fin (k + 2) → ℚ) := by
        rw [consInProof_26]
        intro f hf
        rw [mvPolynomialIdentity_605, (hT x hx).2 f hf, Int.cast_zero]
      obtain ⟨h₁, h₂⟩ := (hE ℚ fun i => ((mvPolynomialDvdAeval c x i : ℤ) : ℚ)).1 _ hI
      refine ⟨fun f hf => ?_, h₂⟩
      have h₃ := h₁ f hf
      rw [mvPolynomialIdentity_605] at h₃
      exact_mod_cast h₃
    have hT₁ : ∀ u ∈ T.image (mvPolynomialDvdAeval c), (∀ i, |(u i : ℝ)| ≤ exp (((n : ℝ) + 2) * J)) ∧ AevalCondition_5 I' u := by
      intro u hu
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hu
      refine ⟨fun i => ?_, (hzeroImpl x hx).1⟩
      have hb := (hT x hx).1
      have hci : (c i : ℝ) ≤ n := by exact_mod_cast hc i
      calc |((mvPolynomialDvdAeval c x i : ℤ) : ℝ)| ≤ |(x i.succ : ℝ)| + (c i : ℝ) * |(x 0 : ℝ)| := by
            simp only [mvPolynomialDvdAeval, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
            refine (abs_sub _ _).trans ?_
            rw [abs_mul, Nat.abs_cast]
        _ ≤ exp J + n * exp J := add_le_add (hb _) (mul_le_mul hci (hb 0) (abs_nonneg _) n.cast_nonneg)
        _ = ((n : ℝ) + 1) * exp J := by ring
        _ ≤ exp (((n : ℝ) + 2) * J) := expBound_79 hJImpl
    have cardExpIdentity : T.card ≤ n * (T.image (mvPolynomialDvdAeval c)).card :=
      cardLeImage_4 c F a ha hlc coreInProof_96 T fun x hx => (hzeroImpl x hx).2
    have hJ' : 1 ≤ ((n : ℝ) + 2) * J := by nlinarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
    have IH := ih (G n) (((n : ℝ) + 2) * J) (G n * (1 + h)) I' (T.image (mvPolynomialDvdAeval c))
      (by have := hG.valuationStrictBound_2 n; omega) hJ' (by positivity) hElimAevalIdentity hPowEqMono hT₁
    set v := G^[6 * k + 1] (G n)
    set N := (n + 2) ^ 2 * v with hN
    have b₀ : n + 2 ≤ G^[6 * k + 2] n := hG.up (i := 1) (hG.addBound_4 n) (by omega)
    have b₁ : v ≤ G^[6 * k + 2] n := le_rfl
    have normIff : n ≤ G^[6 * k + 2] n := hG.bLePow _ _
    have b₂ : (n + 2) ^ 2 ≤ G^[6 * k + 3] n := by rw [sq]; exact hG.mulLeMax b₀ b₀
    have b₃ : N ≤ G^[6 * k + 4] n := hG.mulLeMax b₂ (hG.up b₁ (by omega))
    have b₄ : G N ≤ G^[6 * k + 5] n := hG.powBoundInProof_4 b₃
    have hLe_60 : v * G N ≤ G^[6 * k + 6] n := hG.mulLeMax (hG.up b₁ (by omega)) b₄
    have b₆ : n * v * G N ≤ G^[6 * k + 7] n := by
      rw [mul_assoc]; exact hG.mulLeMax (hG.up normIff (by omega)) hLe_60
    have hPowEqPowLeOne : G N * v * (n + 2) ≤ G^[6 * k + 7] n := by
      rw [mul_comm (G N) v]; exact hG.mulLeMax hLe_60 (hG.up b₀ (by omega))
    have b₈ : v * G N + G N ≤ G^[6 * k + 7] n := hG.add_memInProof hLe_60 (hG.up b₄ (by omega))
    have hPowEqNormIff : n * v ≤ G^[6 * k + 7] n := hG.up (hG.mulLeMax normIff b₁) (by omega)
    have hv₁ : 1 ≤ v := le_trans (by omega) b₀
    have hnN : n * v ≤ N := Nat.mul_le_mul_right _ (by nlinarith)
    rcases IH with valuationCondition_94 | ⟨p', T₁', hsub, hcardImpl, coeffInProof_54, hTopEqBox⟩
    · left
      have hPolynomialDvdG : (n + 2) * (n + 1) ≤ G n :=
        calc (n + 2) * (n + 1) ≤ (n + 2) ^ 2 := by nlinarith
          _ ≤ (n + 2) ^ (n + 2) := Nat.pow_le_pow_right (by omega) (by omega)
          _ ≤ G n := hG.2 n
      have hPowIdentity_251 : ((n : ℝ) + 2) * (n + 1) ≤ G n := by exact_mod_cast hPolynomialDvdG
      have hexpImpl : ((n : ℝ) + 2) * J / ((G n : ℝ) + 1) ≤ J / (n + 1) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      calc (T.card : ℝ) ≤ n * (T.image (mvPolynomialDvdAeval c)).card := by exact_mod_cast cardExpIdentity
        _ ≤ n * (v * exp (((n : ℝ) + 2) * J / ((G n : ℝ) + 1))) := mul_le_mul_of_nonneg_left valuationCondition_94 n.cast_nonneg
        _ ≤ n * (v * exp (J / (n + 1))) := by gcongr
        _ = ((n * v : ℕ) : ℝ) * exp (J / (n + 1)) := by push_cast; ring
        _ ≤ G^[6 * k + 7] n * exp (J / (n + 1)) := by gcongr
    · choose! sf hsfImpl using hTopEqBox
      classical
      set J₂ : ℝ := v * (((n : ℝ) + 2) * J) with hEqInProof_41
      let T₂ := T.filter fun x => mvPolynomialDvdAeval c x ∈ T₁'
      let emb : (Fin (k + 2) → ℤ) → Fin 2 → ℤ := fun x => ![sf (mvPolynomialDvdAeval c x), x 0]
      have hembImpl : Set.InjOn emb T₂ := by
        intro x hx y hy hxy
        have hx' := (Finset.mem_filter.1 (Finset.mem_coe.1 hx)).2
        have hy' := (Finset.mem_filter.1 (Finset.mem_coe.1 hy)).2
        have h₀ : sf (mvPolynomialDvdAeval c x) = sf (mvPolynomialDvdAeval c y) := congr_fun hxy 0
        have h₁ : x 0 = y 0 := congr_fun hxy 1
        refine xEqY_106 c (funext fun i => ?_) h₁
        have hi : ((mvPolynomialDvdAeval c x i : ℤ) : ℚ) = ((mvPolynomialDvdAeval c y i : ℤ) : ℚ) :=
          calc ((mvPolynomialDvdAeval c x i : ℤ) : ℚ) = (p' i).eval (sf (mvPolynomialDvdAeval c x) : ℚ) := ((hsfImpl _ hx').2 i).symm
            _ = (p' i).eval (sf (mvPolynomialDvdAeval c y) : ℚ) := by rw [h₀]
            _ = _ := (hsfImpl _ hy').2 i
        exact_mod_cast hi
      have hCardEqBy_43 : T₁'.card ≤ T₂.card := by
        refine (Finset.card_le_card fun u hu => ?_).trans (Finset.card_image_le (s := T₂) (f := mvPolynomialDvdAeval c))
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 (hsub hu)
        exact Finset.mem_image.2 ⟨x, Finset.mem_filter.2 ⟨hx, hu⟩, rfl⟩
      have hImageEqCard_2 : (T₂.image emb).card = T₂.card := Finset.card_image_of_injOn hembImpl
      have hcardTImpl : T.card ≤ n * v * (T₂.image emb).card :=
        calc T.card ≤ n * (T.image (mvPolynomialDvdAeval c)).card := cardExpIdentity
          _ ≤ n * (v * T₁'.card) := Nat.mul_le_mul_left _ hcardImpl
          _ ≤ n * (v * (T₂.image emb).card) := by rw [hImageEqCard_2]; gcongr
          _ = n * v * (T₂.image emb).card := by ring
      let φ : MvPolynomial (Fin (k + 1)) ℤ →+* ℚ[X] := (MvPolynomial.aeval p').toRingHom
      have hφa : φ (MvPolynomial.C a) = C (a : ℚ) := by simp [φ]
      have hLeadingCoeffDistinct_4 : φ F.leadingCoeff ≠ 0 := by rw [hlc, hφa]; simp [ha]
      have hmonic : (F.map φ * C (C ((a : ℚ)⁻¹))).Monic := by
        rw [Monic, leadingCoeff_mul, leadingCoeff_C, leadingCoeff_map_of_leadingCoeff_ne_zero φ hLeadingCoeffDistinct_4, hlc, hφa,
          ← C_mul, mul_inv_cancel₀ (by exact_mod_cast ha), C_1]
      have hCastRingHomEqTotalDegree : Corollaries.Curves.DegreeLe (F.map φ * C (C ((a : ℚ)⁻¹))) N := by
        refine ⟨?_, fun j => ?_⟩
        · refine natDegree_mul_le.trans ?_
          rw [natDegree_C, add_zero]
          exact natDegree_map_le.trans (coreInProof_96.trans (le_trans (Nat.le_mul_of_pos_right _ hv₁) hnN))
        · rw [coeff_mul_C, coeff_map]
          refine natDegree_mul_le.trans ?_
          rw [natDegree_C, add_zero]
          exact (mvPolynomialLeB p' coeffInProof_54 (F.coeff j)).trans
            ((Nat.mul_le_mul_right _ (hElimAevalIdentity_2 j).1).trans hnN)
      have hByIdentity_620 : J ≤ J₂ := by
        have hv' : (1 : ℝ) ≤ v := by exact_mod_cast hv₁
        rw [hEqInProof_41]; nlinarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
      have helimInProof_2 : CountConditionCondition (F.map φ * C (C ((a : ℚ)⁻¹))) J₂ (T₂.image emb) := by
        intro z hz
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hz
        obtain ⟨hxTImpl, hxs⟩ := Finset.mem_filter.1 hx
        refine ⟨Fin.forall_fin_two.2 ⟨(hsfImpl _ hxs).1, ((hT x hxTImpl).1 0).trans (exp_le_exp.2 hByIdentity_620)⟩, ?_⟩
        show (F.map (MvPolynomial.aeval p').toRingHom * C (C ((a : ℚ)⁻¹))).evalEval (sf (mvPolynomialDvdAeval c x) : ℚ)
          (x 0 : ℚ) = 0
        rw [polynomialEqEval_5, show (fun i => (p' i).eval (sf (mvPolynomialDvdAeval c x) : ℚ)) = fun i => ((mvPolynomialDvdAeval c x i : ℤ) : ℚ)
          from funext (hsfImpl _ hxs).2, (hzeroImpl x hxTImpl).2, zero_mul]
      rcases finsuppEqAdd N J₂ _ _ (hJImpl.trans hByIdentity_620) hmonic hCastRingHomEqTotalDegree helimInProof_2 with hHmonic_14 | ⟨q, hHmonic_10, hHmonic_13, hHmonic_9, hHmonic_12, hHmonic_11⟩
      · left
        have hexpImpl : J₂ / ((N : ℝ) + 1) ≤ J / (n + 1) := by
          have hN' : (N : ℝ) = ((n : ℝ) + 2) ^ 2 * v := by rw [hN]; push_cast; ring
          rw [div_le_div_iff₀ (by positivity) (by positivity), hN', hEqInProof_41]
          have : 0 ≤ J * v * ((n : ℝ) + 2) := by positivity
          nlinarith
        calc (T.card : ℝ) ≤ ((n * v : ℕ) : ℝ) * (T₂.image emb).card := by exact_mod_cast hcardTImpl
          _ ≤ ((n * v : ℕ) : ℝ) * (G N * exp (J₂ / (N + 1))) := by gcongr
          _ ≤ ((n * v : ℕ) : ℝ) * (G N * exp (J / (n + 1))) := by gcongr
          _ = ((n * v * G N : ℕ) : ℝ) * exp (J / (n + 1)) := by push_cast; ring
          _ ≤ G^[6 * k + 7] n * exp (J / (n + 1)) := by gcongr
      · right
        choose! ratFuncEqTop hrf using hHmonic_11
        let filterEmb := T₂.filter fun x => emb x ∈ hHmonic_10
        let p : Fin (k + 2) → ℚ[X] := Fin.cons (q 1) fun i => (p' i).comp (q 0) + C (c i : ℚ) * q 1
        refine ⟨p, filterEmb, (Finset.filter_subset _ _).trans (Finset.filter_subset _ _), ?_, fun i => ?_, fun x hx => ?_⟩
        · have h₄ : hHmonic_10.card ≤ filterEmb.card := by
            refine (Finset.card_le_card fun z hz => ?_).trans (Finset.card_image_le (s := filterEmb) (f := emb))
            obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 (hHmonic_13 hz)
            exact Finset.mem_image.2 ⟨x, Finset.mem_filter.2 ⟨hx, hz⟩, rfl⟩
          calc T.card ≤ n * v * (T₂.image emb).card := hcardTImpl
            _ ≤ n * v * (G N * hHmonic_10.card) := Nat.mul_le_mul_left _ hHmonic_9
            _ ≤ n * v * (G N * filterEmb.card) := by gcongr
            _ = n * v * G N * filterEmb.card := by ring
            _ ≤ G^[6 * k + 7] n * filterEmb.card := Nat.mul_le_mul_right _ b₆
        · refine Fin.cases ((hHmonic_12 1).trans (hG.up b₄ (by omega))) (fun i => ?_) i
          show ((p' i).comp (q 0) + C (c i : ℚ) * q 1).natDegree ≤ _
          refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
          · exact natDegree_comp_le.trans ((Nat.mul_le_mul (coeffInProof_54 i) (hHmonic_12 0)).trans
              (le_trans (Nat.le_add_right _ _) b₈))
          · exact (natDegree_C_mul_le _ _).trans ((hHmonic_12 1).trans (le_trans (Nat.le_add_left _ _) b₈))
        · obtain ⟨hx₂, hxq⟩ := Finset.mem_filter.1 hx
          obtain ⟨hxTImpl, hxs⟩ := Finset.mem_filter.1 hx₂
          obtain ⟨hr₁, hr₂⟩ := hrf _ hxq
          refine ⟨ratFuncEqTop (emb x), hr₁.trans (exp_le_exp.2 ?_), fun i => ?_⟩
          · have hb : ((G N * v * (n + 2) : ℕ) : ℝ) ≤ G^[6 * k + 7] n := by exact_mod_cast hPowEqPowLeOne
            calc (G N : ℝ) * J₂ = ((G N * v * (n + 2) : ℕ) : ℝ) * J := by rw [hEqInProof_41]; push_cast; ring
              _ ≤ _ := mul_le_mul_of_nonneg_right hb (by linarith)
          · have h₀ : (q 0).eval (ratFuncEqTop (emb x) : ℚ) = (sf (mvPolynomialDvdAeval c x) : ℚ) := hr₂ 0
            have h₁ : (q 1).eval (ratFuncEqTop (emb x) : ℚ) = (x 0 : ℚ) := hr₂ 1
            refine Fin.cases h₁ (fun j => ?_) i
            simp only [p, Fin.cons_succ, eval_add, eval_comp, eval_mul, eval_C, h₀, h₁, (hsfImpl _ hxs).2 j]
            simp [mvPolynomialDvdAeval]

theorem expMembershipElim (G G' : ℕ → ℕ) (hG : Arithmetic.V.EffectiveForm.ClosedConditionDimCondition 1 G G') (elim : CharZeroMvPolynomialCondition_15 G) (finsuppEqAdd : MonicDegreeLeCondition_3 G) :
    MvPolynomialSizedCondition G' := by
  intro n m J h I T hm hJImpl hh heightLeFinrank consValFinOne hT
  refine hKHT (by linarith) ?_ (expMembership_10 hG.1 elim finsuppEqAdd m n J h I T hm hJImpl hh heightLeFinrank consValFinOne hT)
  have h₁ : 6 * m + 1 ≤ G^[99] n := by
    have h₂ : (n + 2) ^ 2 ≤ (n + 2) ^ (n + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have h₃ := hG.1.2 n
    have h₄ : G n ≤ G^[99] n := hG.1.up (i := 1) le_rfl (by omega)
    have h₅ : 6 * m + 1 ≤ (n + 2) ^ 2 := by nlinarith [two_mul_le_add_sq n 1]
    omega
  exact (hG.1.powLeSize h₁ le_rfl).trans (hG.2 n)

end Corollaries.IntegralPointsOnCurves
