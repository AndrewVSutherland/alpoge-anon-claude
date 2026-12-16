module
public import P.DiophantineApplications.CurveDerivativeSizes.CorollariesCurvesCondition6
public import P.DiophantineApplications.SuperellipticHeights.HeightOneSpectrum

@[expose] public section

noncomputable section

namespace Corollaries.Curves

open NumberField Module Polynomial IntermediateField Arithmetic.V Arithmetic.V.EffectiveForm AbcStatement Corollaries.ModelValuationSubringFieldAdjoinData Finset

namespace CorollariesCurvesCondition_15

section leibnizInProof

variable {R F : Type} [Field R] [Field F] (z : PointImpl R F)

private theorem pointEq {a : R} (h : a ∈ z.A) : z.val a = z.φ ⟨a, h⟩ := by
  simp [PointImpl.val, h]

private theorem algebraMapInProof_2 {a b : R} (ha : a ∈ z.A) (hb : b ∈ z.A) : z.val (a * b) = z.val a * z.val b := by
  rw [pointEq z ha, pointEq z hb, pointEq z (z.A.mul_mem ha hb), ← map_mul]
  rfl

private theorem valuationBound_11 {a b : R} (ha : a ∈ z.A) (hb : b ∈ z.A) : z.val (a - b) = z.val a - z.val b := by
  rw [pointEq z ha, pointEq z hb, pointEq z (z.A.sub_mem ha hb), ← map_sub]
  rfl

private theorem valueEqZero_2 : z.val 0 = 0 := by
  rw [pointEq z z.A.zero_mem, ← map_zero z.φ]
  rfl

private theorem valuationEqOne : z.val 1 = 1 := by
  rw [pointEq z z.A.one_mem, ← map_one z.φ]
  rfl

private theorem prodIdentity_133 {ι : Type} (s : Finset ι) (f : ι → R) (h : ∀ i ∈ s, f i ∈ z.A) :
    ∏ i ∈ s, f i ∈ z.A ∧ z.val (∏ i ∈ s, f i) = ∏ i ∈ s, z.val (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.prod_empty]
    exact ⟨z.A.one_mem, valuationEqOne z⟩
  | insert a s ha ih =>
    have h' : ∀ i ∈ s, f i ∈ z.A := fun i hi => h i (Finset.mem_insert_of_mem hi)
    obtain ⟨hA, hvImpl⟩ := ih h'
    have hfaImpl := h a (Finset.mem_insert_self a s)
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact ⟨z.A.mul_mem hfaImpl hA, by rw [algebraMapInProof_2 z hfaImpl hA, hvImpl]⟩

private theorem matrixSubtypeMem {a : R} (ha : a ∈ z.A) (h0 : z.val a ≠ 0) (hinv : a⁻¹ ∈ z.A) :
    z.val a⁻¹ = (z.val a)⁻¹ := by
  have ha0 : a ≠ 0 := fun h => h0 (by rw [h, valueEqZero_2])
  have h1 := algebraMapInProof_2 z ha hinv
  rw [mul_inv_cancel₀ ha0, valuationEqOne] at h1
  exact eq_inv_of_mul_eq_one_right h1.symm

end leibnizInProof

section Bounds

variable {G : ℕ → ℕ}

private theorem bBound_32 (hG : ValuationCondition G) (b : ℕ) : b ≤ G b :=
  ((Nat.le_add_right b 2).trans (Nat.le_self_pow (by omega) _)).trans (hG.2 b)

private theorem powLePowLeftPowLePowRightLe_2 (hG : ValuationCondition G) (b : ℕ) : 4 ≤ G b := by
  have h : (2 : ℕ) ^ 2 ≤ (b + 2) ^ (b + 2) :=
    (Nat.pow_le_pow_left (by omega) 2).trans (Nat.pow_le_pow_right (by omega) (by omega))
  exact (by norm_num : 4 = 2 ^ 2) ▸ h.trans (hG.2 b)

private theorem powBoundInProof_6 (hG : ValuationCondition G) {i j : ℕ} (hij : i ≤ j) (b : ℕ) : G^[i] b ≤ G^[j] b := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact ih.trans (by rw [Function.iterate_succ_apply']; exact bBound_32 hG _)

private theorem mulBoundInProof_274 (hG : ValuationCondition G) {y : ℕ} (hy : 4 ≤ y) : 100 * y ≤ G y := by
  have h1 : 6 ^ 3 ≤ (y + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have h2 : (y + 2) ^ 4 ≤ (y + 2) ^ (y + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  calc 100 * y ≤ (y + 2) * (y + 2) ^ 3 := by nlinarith
    _ = (y + 2) ^ 4 := by ring
    _ ≤ _ := h2
    _ ≤ G y := hG.2 y

private theorem oneLePow_9 (hG : ValuationCondition G) {b a₁ a₂ a₃ a₄ : ℕ} (h₁ : a₁ ≤ G b) (h₂ : a₂ ≤ G b)
    (h₃ : a₃ ≤ G b) (h₄ : a₄ ≤ G b) : 16 * a₁ + 16 * a₂ + a₃ + a₄ + 64 ≤ G^[2] b := by
  have h4 := powLePowLeftPowLePowRightLe_2 hG b
  have h := mulBoundInProof_274 hG h4
  rw [show G^[2] b = G (G b) from rfl]
  omega

end Bounds

private theorem inlCondition {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {t y f : K} {g g' : ℕ}
    {H H' : ℝ} (h : InlCondition F t y g H f) (hg : g ≤ g') (hH : H ≤ H') : InlCondition F t y g' H' f := by
  obtain ⟨A, B, hB, hA, hBd, coeffInProof_56, coeffInProof_57, he⟩ := h
  exact ⟨A, B, hB, ⟨hA.1.trans hg, fun i => (hA.2 i).trans hg⟩, hBd.trans hg,
    fun i j => (coeffInProof_56 i j).trans hH, fun j => (coeffInProof_57 j).trans hH, he⟩

private theorem fIdentityHDrestrict {k K : Type} [Field k] [CharZero k] [Field K] [Algebra k K] {𝓑 : MatrixIsSymmHermiteHermiteData k K}
    {ι : Type} [DecidableEq ι] (fIdentity : CharZeroAdjoinCondition) (hK : IsCurveFunctionField k K) (P : PadicAlgClCondition 𝓑.D (𝓑.CardCarrier ⊕ ι)) :
    Nonempty (EtaleCoordinatesCoordConstPrimesData P) := by
  obtain ⟨E, _, _, _, _, y, -, hadj, hind, hderImpl⟩ := fIdentity k K P.L hK
  choose D hDrestrict hDy using fun j => hderImpl (P.pd j) 0
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  exact ⟨{ E := E, y := y, independent := hind, adjoin_eq := hadj, pd := D, hAlgebraMapIdentity_2 := hDrestrict
           hValueEqZero_5 := fun j f => by simp [hDy] }⟩

end CorollariesCurvesCondition_15

open CorollariesCurvesCondition_15 in
theorem hEvalHcard : CorollariesCurvesCondition_15 := by
  intro hVal hdiscInProof_3 dvdTrans_2 fieldInProof_14 hPCImpl hEval_12 hPowBound_76 hEval_14 hPow supportRenameOfInjective hEval sumElimInProof_5 hGlobal hEval_15 cardCondition_61 valuationCondition_92 computableInProof_172 argumentInProof_13
    xRepInProof_4 hzInProof_4 G G' liftInProof_39 hzInProof_6 hSInProof_4 F K _ _ _ _ 𝓑 P₀ y g H q P z hS hPl hN hz
  have hG := liftInProof_39.1
  obtain ⟨Γ, hcard, hrep, hΓ, hm⟩ := fieldInProof_14 G hG F K 𝓑 P₀ y g H q hS hPl hN
  have hGG' : ∀ b, G b ≤ G' b := fun b => (powBoundInProof_6 hG (by norm_num : 1 ≤ 99) b).trans (liftInProof_39.2 b)
  have hH : 0 ≤ H := (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Corollaries.valueNonneg_2 _).trans
    hS.height_le
  have hG2Impl : G (G g) ≤ G' g := (powBoundInProof_6 hG (by norm_num : 2 ≤ 99) g).trans (liftInProof_39.2 g)
  refine ⟨Γ, hcard.trans (hGG' g), fun f hf => inlCondition (hrep f hf) hG2Impl
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hG2Impl) (by linarith)), ?_⟩
  intro M _ _ _ x k D L S hM hx hD hL hT e he β
  have cardLeOfAddLeRight : ∀ j, 𝓑.t ∈ (q j).1 := fun j => ((hPl j).2.2 𝓑.t (Or.inl rfl)).1
  have hDLtQ : ∀ j l, 𝓑.dual l ∈ (q j).1 := fun j l => ((hPl j).2.2 _ (Or.inr (Or.inr (Or.inr ⟨l, rfl⟩)))).1
  have hsq : ∀ j b, 𝓑.s b ∈ (q j).1 := fun j b =>
    show 𝓑.t ^ (b.2 : ℕ) * 𝓑.dual b.1 ∈ (q j).1 from mul_mem (pow_mem (cardLeOfAddLeRight j) _) (hDLtQ j _)
  have hsx : ∀ i a, 𝓑.s a ∈ (x i).1 := fun i a => (hT.deriv i _ (hΓ.2.2.1 a)).1
  obtain ⟨P'⟩ := hPow F K hS.aevalEqAlgebraMap 𝓑.D (𝓑.CardCarrier ⊕ M)
  obtain ⟨z', hz'⟩ := hEval F K 𝓑.D (𝓑.CardCarrier ⊕ M) P' (Sum.elim q x) (by
    rintro (j | i) f hf
    · exact (hPl j).1 f hf
    · exact hx i f hf)
  obtain ⟨-, hvalImpl⟩ := dvdTrans_2 F K 𝓑 q M x P z P' z' supportRenameOfInjective (fun j => (hPl j).1) hN hsq hsx hz hz' e D β
  obtain ⟨S', hS'⟩ := hdiscInProof_3 P'.L F M L S z' fun j _ => by
    have h := hz'.const ((j : F)⁻¹)
    rw [map_inv₀, map_natCast] at h
    exact h
  obtain ⟨Y⟩ := fIdentityHDrestrict (𝓑 := 𝓑) sumElimInProof_5 hS.aevalEqAlgebraMap P'
  obtain ⟨𝒪⟩ := hGlobal F K 𝓑 M P' Y
  obtain ⟨Φ, hΦ⟩ := hEval_12 F K 𝓑 M P' Y e
  obtain ⟨Φ₀, pointIsOfFinAddOrder⟩ := hEval_12 F K 𝓑 M P' Y 0
  obtain ⟨i₀⟩ := ‹Nonempty M›
  have hconst : ∀ c : F, DualCardCondition 𝓑 q c → c ∈ S.V 0 1 0 := by
    intro c hc
    have hf := hΓ.2.2.2.2.2 c hc
    have h := (hT.deriv i₀ _ hf).2 0 (Nat.zero_le _)
    obtain ⟨-, hvImpl⟩ := hz'.mem (.inr i₀) _ (hT.deriv i₀ _ hf).1
    change z'.val _ = valueImpl (x i₀) _ at hvImpl
    rw [AlgHom.commutes, (hz'.const c).2] at hvImpl
    rw [Function.iterate_zero, id, ← hvImpl] at h
    simpa using h
  have primeCondition_26 : ∀ e' : ℕ, formallyUnramifiedIdeal P' e' ∈ z'.A ∧
      z'.val (formallyUnramifiedIdeal P' e') = ∏ j, ((e' : F) - valueImpl (q j) 𝓑.t) := by
    intro e'
    have hmem : ∀ j ∈ (univ : Finset 𝓑.CardCarrier), (e' : P'.L) - P'.x (.inl j) 𝓑.t ∈ z'.A ∧
        z'.val ((e' : P'.L) - P'.x (.inl j) 𝓑.t) = (e' : F) - valueImpl (q j) 𝓑.t := by
      intro j _
      have hc := hz'.const (e' : F)
      rw [map_natCast] at hc
      obtain ⟨hA, hvImpl⟩ := hz'.mem (.inl j) 𝓑.t (cardLeOfAddLeRight j)
      exact ⟨z'.A.sub_mem hc.1 hA, by rw [valuationBound_11 z' hc.1 hA, hc.2, hvImpl]; rfl⟩
    obtain ⟨hA, hvImpl⟩ := prodIdentity_133 z' univ _ fun j hj => (hmem j hj).1
    refine ⟨hA, ?_⟩
    rw [formallyUnramifiedIdeal, hvImpl]
    exact Finset.prod_congr rfl fun j hj => (hmem j hj).2
  have hnz : ∀ e' ≤ Fintype.card 𝓑.CardCarrier, ∏ j, ((e' : F) - valueImpl (q j) 𝓑.t) ≠ 0 := fun e' heImpl =>
    Finset.prod_ne_zero_iff.2 fun j _ => sub_ne_zero.2 (hN.2.1 j e' heImpl).symm
  have infinitePlaceInProof_41 : ∀ e₁ ≤ Fintype.card 𝓑.CardCarrier, ∀ e₂ ≤ Fintype.card 𝓑.CardCarrier,
      formallyUnramifiedIdeal P' e₁ / formallyUnramifiedIdeal P' e₂ ∈ S'.V 0 2 (16 * (𝓑.m + Fintype.card 𝓑.CardCarrier + 4)) := by
    intro e₁ he₁ e₂ he₂
    obtain ⟨hA₁, hv₁⟩ := primeCondition_26 e₁
    obtain ⟨hA₂, hv₂⟩ := primeCondition_26 e₂
    have h0 : z'.val (formallyUnramifiedIdeal P' e₂) ≠ 0 := by rw [hv₂]; exact hnz e₂ he₂
    have hinv := hz'.inv _ hA₂ h0
    rw [hS', div_eq_mul_inv]
    refine ⟨z'.A.mul_mem hA₁ hinv, ?_⟩
    rw [algebraMapInProof_2 z' hA₁ hinv, matrixSubtypeMem z' hA₂ h0 hinv, hv₁, hv₂]
    have h := (S.mul_mem _ _ _ _ _ _ _ _ (hconst _ (Or.inr (Or.inr ⟨e₁, he₁, Or.inr (Or.inl rfl)⟩)))
      (hconst _ (Or.inr (Or.inr ⟨e₂, he₂, Or.inr (Or.inr rfl)⟩))))
    exact S.mono 0 2 2 0 _ le_rfl (Nat.zero_le _) (by simpa [one_add_one_eq_two] using h)
  have ht : 𝓑.t ∈ Γ := hΓ.1
  have hdiff : ∀ i (e' : ℕ), e' ≤ Fintype.card 𝓑.CardCarrier →
      (P'.x (.inr i) 𝓑.t - (e' : P'.L))⁻¹ ∈ S'.V (Pi.single i 1) 0 0 := by
    intro i e' heImpl
    obtain ⟨hNeInProof, hLogLeZ⟩ := hT.diff i (e' : F) (Or.inr (Or.inr ⟨e', heImpl, rfl⟩))
    obtain ⟨hxA, hxv⟩ := hz'.mem (.inr i) 𝓑.t (hT.deriv i _ ht).1
    change z'.val _ = valueImpl (x i) 𝓑.t at hxv
    have hc := hz'.const (e' : F)
    rw [map_natCast] at hc
    have hMem_23 := z'.A.sub_mem hxA hc.1
    have huv : z'.val (P'.x (.inr i) 𝓑.t - (e' : P'.L)) = valueImpl (x i) 𝓑.t - e' := by
      rw [valuationBound_11 z' hxA hc.1, hxv, hc.2]
    have h0 : z'.val (P'.x (.inr i) 𝓑.t - (e' : P'.L)) ≠ 0 := by rw [huv]; exact sub_ne_zero.2 hNeInProof
    have hinv := hz'.inv _ hMem_23 h0
    rw [hS']
    exact ⟨hinv, by rw [matrixSubtypeMem z' hMem_23 h0 hinv, huv]; exact hLogLeZ⟩
  set c := 16 * (𝓑.m + Fintype.card 𝓑.CardCarrier + 4) with hc
  have hcoeff : ∀ (l : M) (n : ℕ) (i : M) (j : ℕ), n + j + 1 ≤ L → 𝒪.coeff (.inr i) j (Y.aevalIffInr l n i) ∈
      S'.V (Pi.single l (n + 1 : ℤ) + Pi.single i (j : ℤ)) 6 (c + 16 * (n + j)) := by
    intro l n i j hnj
    have h := hPCImpl hVal argumentInProof_13 F K 𝓑 y H q Γ M x L S P' z' Y 𝒪 hPl hN hΓ hx hz' hT l n i j hnj
    rw [hS']
    exact ⟨h.1, by convert h.2 using 2; rw [hc]; ring⟩
  have hmat : ∀ (l : M) (n : ℕ) a b, n + 1 ≤ L → Φ.matrixInProof_169 (Y.valuationEqOne_2 l n) a b ∈
      S'.V (Pi.single l (n + 1 : ℤ)) 6 (c + 16 * n) ∧
      Φ₀.matrixInProof_169 (Y.valuationEqOne_2 l n) a b ∈ S'.V (Pi.single l (n + 1 : ℤ)) 6 (c + 16 * n) := by
    intro l n a b hn
    have h := hPowBound_76 hVal argumentInProof_13 F K 𝓑 y H q Γ M x L S P' z' Y e Φ hPl hN hΓ hx hz' hT he hΦ l n a b hn
    have h₀ := hPowBound_76 hVal argumentInProof_13 F K 𝓑 y H q Γ M x L S P' z' Y 0 Φ₀ hPl hN hΓ hx hz' hT (Nat.zero_le _) pointIsOfFinAddOrder l n a b hn
    rw [hS', hS']
    exact ⟨⟨h.1, by convert h.2 using 2; rw [hc]; ring⟩, ⟨h₀.1, by convert h₀.2 using 2; rw [hc]; ring⟩⟩
  have hCircleIntegrableEqCongrCodiscrete : Fintype.card 𝓑.CardCarrier ≤ g := hS.card_le
  have hD2Impl : G^[2] (Fintype.card M + 𝓑.m + k) ≤ D := by
    have h₁ : Fintype.card M + 𝓑.m + k ≤ G^[2] (g + k) := by
      have := oneLePow_9 hG (b := g + k) (a₁ := 0) (a₂ := 0) (a₃ := Fintype.card M + k) (a₄ := 𝓑.m)
        (Nat.zero_le _) (Nat.zero_le _) ((by omega : Fintype.card M + k ≤ g + k).trans (bBound_32 hG _))
        (hm.trans (hG.1 (by omega)))
      omega
    calc G^[2] (Fintype.card M + 𝓑.m + k) ≤ G^[2] (G^[2] (g + k)) := (hG.1.iterate 2) h₁
      _ = G^[4] (g + k) := by rw [← Function.iterate_add_apply]
      _ ≤ G^[99] (g + k) := powBoundInProof_6 hG (by norm_num) _
      _ ≤ G' (g + k) := liftInProof_39.2 _
      _ ≤ D := hD
  have key := hEval_14 G hG hSInProof_4 hzInProof_4 argumentInProof_13 xRepInProof_4 cardCondition_61 valuationCondition_92 computableInProof_172 F K 𝓑 M P' Y 𝒪 e Φ Φ₀ c k D L S' hD2Impl hL
    hcoeff hmat (fun i => ⟨hdiff i e he, by simpa using hdiff i 0 (Nat.zero_le _)⟩)
    (infinitePlaceInProof_41 e he 0 (Nat.zero_le _)) (infinitePlaceInProof_41 0 (Nat.zero_le _) e he) β
  rw [hS'] at key
  rw [← hvalImpl]
  refine S.mono _ _ _ _ _ le_rfl ?_ key.2
  have h₁ : c + Fintype.card M + 𝓑.m + D ≤ G^[2] (g + D) := by
    have := oneLePow_9 hG (b := g + D) (a₁ := 𝓑.m) (a₂ := Fintype.card 𝓑.CardCarrier)
      (a₃ := Fintype.card M + D) (a₄ := 𝓑.m) (hm.trans (hG.1 (by omega)))
      ((hCircleIntegrableEqCongrCodiscrete.trans (by omega : g ≤ g + D)).trans (bBound_32 hG _))
      ((by omega : Fintype.card M + D ≤ g + D).trans (bBound_32 hG _)) (hm.trans (hG.1 (by omega)))
    rw [hc]
    omega
  calc G^[3] (c + Fintype.card M + 𝓑.m + D) ≤ G^[3] (G^[2] (g + D)) := (hG.1.iterate 3) h₁
    _ = G^[5] (g + D) := by rw [← Function.iterate_add_apply]
    _ ≤ G^[99] (g + D) := powBoundInProof_6 hG (by norm_num) _
    _ ≤ G' (g + D) := liftInProof_39.2 _

end Corollaries.Curves
