module

public import P.BinaryFormInterpolation.NodePolynomials.MulDivByMonicCancelLeftNode
public import P.RationalPointApproximation.TruncationBounds.Matrix
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.WithBotHomogenize

@[expose] public section

noncomputable section

namespace ArtinLSeries.NodeInterpolation.NodeXPowCompTheory.CompXXPowCompTheory

open ArithmeticProofFramework ArithmeticProofFramework.BinaryForms Matrix Polynomial
open ArithmeticProofFramework.ArithmeticGaussianGeometry hiding X

section Poly

def algebraicIndependentEqZero (i : ℕ) (f : ℚ[X]) : ℚ[X] := ∑ r : Fin i, C (f.coeff r) * X ^ (r : ℕ)

theorem depIdentity_14 (i : ℕ) (f : ℚ[X]) (d : ℕ) : (algebraicIndependentEqZero i f).coeff d = if d < i then f.coeff d else 0 := by
  simp only [algebraicIndependentEqZero, finset_sum_coeff, coeff_C_mul_X_pow]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨d, h⟩]
    · simp
    · intro b _ hb
      rw [if_neg]
      intro h'
      exact hb (Fin.ext h'.symm)
    · simp
  · refine Finset.sum_eq_zero fun r _ => ?_
    rw [if_neg]
    intro h'
    exact h (h' ▸ r.isLt)

theorem degreeLtI (i : ℕ) (f : ℚ[X]) : (algebraicIndependentEqZero i f).degree < i := degree_sum_fin_lt _

theorem natDegreeLeSub_6 (i : ℕ) (f : ℚ[X]) : (algebraicIndependentEqZero i f).natDegree ≤ i - 1 := by
  apply natDegree_sum_le_of_forall_le
  intro r _
  exact (natDegree_C_mul_X_pow_le _ _).trans (by have := r.isLt; omega)

theorem powDvdSub_11 (i : ℕ) (f : ℚ[X]) : X ^ i ∣ f - algebraicIndependentEqZero i f := by
  rw [X_pow_dvd_iff]
  intro d hd
  rw [coeff_sub, depIdentity_14, if_pos hd, sub_self]

theorem powDvdSub_7 {i : ℕ} {g : ℚ[X]} (a : ℚ) (h : X ^ i ∣ g) :
    (X - C a) ^ i ∣ g.comp (X - C a) := by
  obtain ⟨t, rfl⟩ := h
  exact ⟨t.comp (X - C a), by rw [mul_comp, X_pow_comp]⟩

theorem powDivisibility_33 {i : ℕ} (a : ℚ) (P q : ℚ[X])
    (hq : ∀ j < i, (q * P.comp (X + C a) ^ i).coeff j = if j = 0 then 1 else 0) (c : ℕ) :
    (X - C a) ^ i ∣ (algebraicIndependentEqZero i (q * algebraicIndependentEqZero i ((X + C a) ^ c))).comp (X - C a) * P ^ i - X ^ c := by
  have h1 : X ^ i ∣ q * P.comp (X + C a) ^ i - 1 := by
    rw [X_pow_dvd_iff]
    intro d hd
    rw [coeff_sub, hq d hd, coeff_one]
    simp
  have h2 := powDvdSub_11 i (q * algebraicIndependentEqZero i ((X + C a) ^ c))
  have h3 := powDvdSub_11 i ((X + C a) ^ c)
  have h4 : X ^ i ∣ algebraicIndependentEqZero i (q * algebraicIndependentEqZero i ((X + C a) ^ c)) * P.comp (X + C a) ^ i - (X + C a) ^ c := by
    have e : algebraicIndependentEqZero i (q * algebraicIndependentEqZero i ((X + C a) ^ c)) * P.comp (X + C a) ^ i - (X + C a) ^ c =
        algebraicIndependentEqZero i ((X + C a) ^ c) * (q * P.comp (X + C a) ^ i - 1) - ((X + C a) ^ c - algebraicIndependentEqZero i ((X + C a) ^ c))
          - (q * algebraicIndependentEqZero i ((X + C a) ^ c) - algebraicIndependentEqZero i (q * algebraicIndependentEqZero i ((X + C a) ^ c))) * P.comp (X + C a) ^ i := by
      ring
    rw [e]
    exact dvd_sub (dvd_sub (dvd_mul_of_dvd_right h1 _) h3) (dvd_mul_of_dvd_left h2 _)
  have h5 := powDvdSub_7 a h4
  have e2 : (X + C a).comp (X - C a) = X := by simp
  simpa only [sub_comp, mul_comp, pow_comp, comp_assoc, e2, comp_X] using h5

theorem prodDvdUniv {k : ℕ} (a : Fin k → ℚ) (ha : Function.Injective a) {s i : ℕ} (q : Fin k → ℚ[X])
    (hq : ∀ v, ∀ j < i, (q v * (∏ w ∈ Finset.univ.erase v, (X - C (a w))).comp (X + C (a v)) ^ i).coeff j
      = if j = 0 then 1 else 0) (c : ℕ) :
    (∏ w, (X - C (a w))) ^ (s + i) ∣ ∑ v, (X - C (a v)) ^ s *
        (algebraicIndependentEqZero i (q v * algebraicIndependentEqZero i ((X + C (a v)) ^ c))).comp (X - C (a v)) *
        (∏ w ∈ Finset.univ.erase v, (X - C (a w))) ^ (s + i) - (∏ w, (X - C (a w))) ^ s * X ^ c := by
  have hL : (∏ w, (X - C (a w))) ^ (s + i) = ∏ w, (X - C (a w)) ^ (s + i) :=
    (Finset.prod_pow _ _ _).symm
  rw [hL]
  refine Finset.prod_dvd_of_coprime (fun x _ y _ hxy => ((pairwise_coprime_X_sub_C ha) hxy).pow)
    fun v _ => ?_
  obtain ⟨t, ht⟩ := powDivisibility_33 (a v) (∏ w ∈ Finset.univ.erase v, (X - C (a w))) (q v) (hq v) c
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v), add_sub_right_comm]
  refine dvd_add ⟨(∏ w ∈ Finset.univ.erase v, (X - C (a w))) ^ s * t, ?_⟩
    (Finset.dvd_sum fun w hw => ?_)
  · rw [← Finset.mul_prod_erase Finset.univ (fun w => X - C (a w)) (Finset.mem_univ v)]
    rw [mul_pow, pow_add, pow_add]
    linear_combination ((X - C (a v)) ^ s * (∏ w ∈ Finset.univ.erase v, (X - C (a w))) ^ s) * ht
  · apply Dvd.dvd.mul_left
    apply pow_dvd_pow_of_dvd
    exact Finset.dvd_prod_of_mem (fun w' => X - C (a w'))
      (Finset.mem_erase.2 ⟨(Finset.ne_of_mem_erase hw).symm, Finset.mem_univ v⟩)

theorem univEqProd {k : ℕ} (hk : 0 < k) (a : Fin k → ℚ) (ha : Function.Injective a) {s i : ℕ}
    (hsi : 0 < s + i) (q : Fin k → ℚ[X])
    (hq : ∀ v, ∀ j < i, (q v * (∏ w ∈ Finset.univ.erase v, (X - C (a w))).comp (X + C (a v)) ^ i).coeff j
      = if j = 0 then 1 else 0) (c : ℕ) :
    ∑ v, (X - C (a v)) ^ s * (algebraicIndependentEqZero i (q v * algebraicIndependentEqZero i ((X + C (a v)) ^ c))).comp (X - C (a v)) *
        (∏ w ∈ Finset.univ.erase v, (X - C (a w))) ^ (s + i) =
      ((∏ w, (X - C (a w))) ^ s * X ^ c) %ₘ (∏ w, (X - C (a w))) ^ (s + i) := by
  have hm : (∏ w, (X - C (a w))).Monic := monic_prod_of_monic _ _ fun w _ => monic_X_sub_C (a w)
  have hmonImpl : ((∏ w, (X - C (a w))) ^ (s + i)).Monic := hm.pow _
  rw [← modByMonic_eq_of_dvd_sub hmonImpl (prodDvdUniv a ha q hq c), (modByMonic_eq_self_iff hmonImpl).2]
  apply degree_lt_degree
  rw [hm.natDegree_pow, natDegree_prod_of_monic _ _ fun w _ => monic_X_sub_C (a w)]
  simp only [natDegree_X_sub_C, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    mul_one]
  have hb : ∀ v ∈ (Finset.univ : Finset (Fin k)), natDegree ((X - C (a v)) ^ s *
      (algebraicIndependentEqZero i (q v * algebraicIndependentEqZero i ((X + C (a v)) ^ c))).comp (X - C (a v)) *
      (∏ w ∈ Finset.univ.erase v, (X - C (a w))) ^ (s + i)) ≤ s + i - 1 + (s + i) * (k - 1) := by
    intro v _
    have e1 : ((X - C (a v)) ^ s).natDegree = s := by
      rw [(monic_X_sub_C (a v)).natDegree_pow, natDegree_X_sub_C, mul_one]
    have e2 : ((algebraicIndependentEqZero i (q v * algebraicIndependentEqZero i ((X + C (a v)) ^ c))).comp (X - C (a v))).natDegree ≤ i - 1 := by
      rw [natDegree_comp, natDegree_X_sub_C, mul_one]
      exact natDegreeLeSub_6 _ _
    have e3Impl : ((∏ w ∈ Finset.univ.erase v, (X - C (a w))) ^ (s + i)).natDegree = (s + i) * (k - 1) := by
      rw [(monic_prod_of_monic _ _ fun w _ => monic_X_sub_C (a w)).natDegree_pow,
        natDegree_prod_of_monic _ _ fun w _ => monic_X_sub_C (a w)]
      simp [natDegree_X_sub_C, Finset.card_erase_of_mem]
    rcases Nat.eq_zero_or_pos i with h0 | h0
    · subst h0
      simp [algebraicIndependentEqZero]
    · calc _ ≤ _ := natDegree_mul_le
        _ ≤ _ := add_le_add natDegree_mul_le le_rfl
        _ ≤ _ := by
          rw [e1, e3Impl]
          generalize (s + i) * (k - 1) = M at *
          omega
  refine (natDegree_sum_le_of_forall_le _ _ hb).trans_lt ?_
  show s + i - 1 + (s + i) * (k - 1) < (s + i) * k
  have h1 : (s + i) * k = (s + i) * (k - 1) + (s + i) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega]
    ring
  rw [h1]
  generalize (s + i) * (k - 1) = M
  omega

theorem coeffIdentity_100 {p : ℚ[X]} {R : ℕ} (hp : p.degree < R) (r : ℚ[X]) :
    p.comp r = ∑ j : Fin R, C (p.coeff j) * r ^ (j : ℕ) := by
  conv_lhs => rw [← ValInjValAddNatTheory.coeffEqF_2 hp]
  simp only [sum_comp, mul_comp, C_comp, X_pow_comp]

theorem degreeLtWithBot_2 (s i : ℕ) (f : ℚ[X]) : (X ^ s * algebraicIndependentEqZero i f).degree < ((s + i : ℕ) : WithBot ℕ) := by
  rw [degree_lt_iff_coeff_zero]
  intro d hd
  rw [coeff_X_pow_mul', depIdentity_14]
  split_ifs <;> first | rfl | omega

end Poly

theorem mulIdentity_917 {α β γ : Type} [Fintype β] (M : Matrix α β ℚ) (N : Matrix β γ ℚ)
    (x : α) (y : γ) : (M * N) x y = (M *ᵥ fun l => N l y) x := rfl

theorem truncEqPolynomial (a : ℚ) (i e : ℕ) (l : Fin i) (c : Fin e) :
    (trunc ℚ i e * symPowMatrix !![1, a; 0, 1] e) l c = ((X + C a) ^ (c : ℕ)).coeff l := by
  rw [Matrix.mul_apply]
  have hf : ∀ m : Fin e, symPowMatrix !![1, a; 0, 1] e m c = ((X + C a) ^ (c : ℕ)).coeff m := by
    intro m
    simp [symPowMatrix, rowPolynomial]
  simp only [hf, trunc]
  by_cases hle : (l : ℕ) < e
  · rw [Finset.sum_eq_single ⟨l, hle⟩ (fun b _ hb => by rw [if_neg (fun h => hb (Fin.ext h.symm)), zero_mul])
      (by simp)]
    simp
  · rw [Finset.sum_eq_zero (fun b _ => by rw [if_neg (fun h : (l : ℕ) = b => hle (by rw [h]; exact b.isLt)), zero_mul])]
    rw [coeff_eq_zero_of_natDegree_lt]
    exact lt_of_le_of_lt (natDegree_pow_le_of_le _ (natDegree_X_add_C a).le) (by have := c.isLt; omega)

variable {A : ArithmeticGaussianGeometry} {k : ℕ} (F : NodeInjInjectiveNodeData A k)

def matrixInProof_676 (q : Fin k → ℚ[X]) (i e : ℕ) : Matrix (Fin (2 * F.intermediateFieldFrame) × Fin k) (Fin e) ℚ :=
  Matrix.of fun fIff n => (polyMulMatrix ((Polynomial.X : ℚ[X]) ^ (2 * F.intermediateFieldFrame - i)) i (2 * F.intermediateFieldFrame) *
    polyMulMatrix (q fIff.2) i i * matrixInProof_66 (F.E.g fIff.2) i e) fIff.1 n

theorem matrixEqNode (q : Fin k → ℚ[X]) (i e : ℕ) (j : Fin (2 * F.intermediateFieldFrame)) (v : Fin k) (c : Fin e) :
    matrixInProof_676 F q i e (j, v) c =
      (X ^ (2 * F.intermediateFieldFrame - i) * algebraicIndependentEqZero i (q v * algebraicIndependentEqZero i ((X + C (F.node v : ℚ)) ^ (c : ℕ)))).coeff j := by
  have hg : F.E.g v = !![1, -(F.node v : ℚ); 0, 1] := by
    rw [F.E.cast v, F.hZModIdentity_3 v]
    ext a b
    fin_cases a <;> fin_cases b <;> simp [ArtinLSeries.NodeInterpolation.zMod_9, intMatrixCast]
  have hJImpl : (fun l => matrixInProof_66 (F.E.g v) i e l c) =
      ValInjValAddNatTheory.prodGt i (algebraicIndependentEqZero i ((X + C (F.node v : ℚ)) ^ (c : ℕ))) := by
    funext l
    rw [hg, ZeroFreeHalfPlane.matrixEqTrunc, truncEqPolynomial]
    simp only [ValInjValAddNatTheory.prodGt, depIdentity_14, if_pos l.isLt]
  have hcol : (fun l => (polyMulMatrix (q v) i i * matrixInProof_66 (F.E.g v) i e) l c) =
      ValInjValAddNatTheory.prodGt i (algebraicIndependentEqZero i (q v * algebraicIndependentEqZero i ((X + C (F.node v : ℚ)) ^ (c : ℕ)))) := by
    funext l
    rw [mulIdentity_917, hJImpl, ValInjValAddNatTheory.matrixEqProdGt _ (degreeLtI _ _)]
    simp only [ValInjValAddNatTheory.prodGt, depIdentity_14, if_pos l.isLt]
  unfold matrixInProof_676
  rw [Matrix.of_apply, Matrix.mul_assoc, mulIdentity_917, hcol,
    ValInjValAddNatTheory.matrixEqProdGt _ (degreeLtI _ _)]
  rfl

theorem matrixIdentity_681 {i : ℕ} (hi : i ≤ 2 * F.intermediateFieldFrame) (q : Fin k → ℚ[X])
    (hq : ∀ v, ∀ j < i, (q v * ((F.univErase v).map (Int.castRingHom ℚ)).comp
      (Polynomial.X + Polynomial.C (F.node v : ℚ)) ^ i).coeff j = if j = 0 then 1 else 0) (e : ℕ) :
    intMatrixCast ℚ (lift F (2 * F.intermediateFieldFrame - i) e) = intMatrixCast ℚ F.matrixInProof_40 * matrixInProof_676 F q i e := by
  obtain ⟨a, mvPowerSeriesSlice⟩ : ∃ a : Fin k → ℚ, a = fun v => (F.node v : ℚ) := ⟨_, rfl⟩
  have hav : ∀ v, (F.node v : ℚ) = a v := fun v => by rw [mvPowerSeriesSlice]
  have ha : Function.Injective a := by
    intro x y h
    rw [← hav, ← hav] at h
    exact F.inj (by exact_mod_cast h)
  have hUnivEraseEqUniv : ∀ v, (F.univErase v).map (Int.castRingHom ℚ) = ∏ w ∈ Finset.univ.erase v, (X - C (a w)) := by
    intro v
    simp only [NodeInjInjectiveNodeData.univErase, Polynomial.map_prod, Polynomial.map_sub, map_X, map_C, Int.coe_castRingHom, hav]
  have hPi : F.polynomialNode_3.map (Int.castRingHom ℚ) = ∏ w, (X - C (a w)) := by
    simp only [NodeInjInjectiveNodeData.polynomialNode_3, Polynomial.map_prod, Polynomial.map_sub, map_X, map_C, Int.coe_castRingHom, hav]
  obtain ⟨s, hs⟩ : ∃ s, 2 * F.intermediateFieldFrame = s + i := ⟨2 * F.intermediateFieldFrame - i, by omega⟩
  have hsub : 2 * F.intermediateFieldFrame - i = s := by omega
  have hk : 0 < k := by have := F.two_le; omega
  have hsi : 0 < s + i := by have := F.hOneBound_6; omega
  have hq' : ∀ v, ∀ j < i, (q v * (∏ w ∈ Finset.univ.erase v, (X - C (a w))).comp (X + C (a v)) ^ i).coeff j
      = if j = 0 then 1 else 0 := by
    intro v j hj
    rw [← hUnivEraseEqUniv, ← hav]
    exact hq v j hj
  have hmonImpl : (F.polynomialNode_3 ^ (2 * F.intermediateFieldFrame)).Monic :=
    (monic_prod_of_monic _ _ fun w _ => monic_X_sub_C _).pow _
  have hSubringGtMvPolynomial : ∀ (n : Fin (k * (2 * F.intermediateFieldFrame))) (j : Fin (2 * F.intermediateFieldFrame)) (v : Fin k), intMatrixCast ℚ F.matrixInProof_40 n (j, v) =
      ((X - C (a v)) ^ (j : ℕ) * (∏ w ∈ Finset.univ.erase v, (X - C (a w))) ^ (s + i)).coeff n := by
    intro n j v
    have hm : ((X - C (F.node v)) ^ (j : ℕ) * F.univErase v ^ (2 * F.intermediateFieldFrame)).map (Int.castRingHom ℚ) =
        (X - C (a v)) ^ (j : ℕ) * (∏ w ∈ Finset.univ.erase v, (X - C (a w))) ^ (s + i) := by
      rw [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_pow, hUnivEraseEqUniv, Polynomial.map_sub, map_X,
        map_C, ← hs, eq_intCast, hav]
    rw [← hm, coeff_map]
    rfl
  ext n c
  have hL : intMatrixCast ℚ (lift F (2 * F.intermediateFieldFrame - i) e) n c =
      (((∏ w, (X - C (a w))) ^ s * X ^ (c : ℕ)) %ₘ (∏ w, (X - C (a w))) ^ (s + i)).coeff n := by
    have hm : ((F.polynomialNode_3 ^ s * X ^ (c : ℕ)) %ₘ F.polynomialNode_3 ^ (2 * F.intermediateFieldFrame)).map (Int.castRingHom ℚ) =
        ((∏ w, (X - C (a w))) ^ s * X ^ (c : ℕ)) %ₘ (∏ w, (X - C (a w))) ^ (s + i) := by
      rw [map_modByMonic _ hmonImpl, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_pow,
        Polynomial.map_pow, map_X, hPi, hs]
    rw [← hm, coeff_map, ← hsub]
    rfl
  rw [hL, ← univEqProd hk a ha hsi q hq' (c : ℕ), Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm,
    finset_sum_coeff]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hdegImpl := degreeLtWithBot_2 s i (q v * algebraicIndependentEqZero i ((X + C (a v)) ^ (c : ℕ)))
  rw [← hs] at hdegImpl
  have hc := coeffIdentity_100 hdegImpl (X - C (a v))
  rw [mul_comp, X_pow_comp] at hc
  rw [hc, Finset.sum_mul, finset_sum_coeff]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hSubringGtMvPolynomial, matrixEqNode, hav, hsub, mul_assoc, coeff_C_mul, mul_comm]

end ArtinLSeries.NodeInterpolation.NodeXPowCompTheory.CompXXPowCompTheory
