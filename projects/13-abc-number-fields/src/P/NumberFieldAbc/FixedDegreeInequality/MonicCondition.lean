import P.NumberFieldAbc.FixedDegreeInequality.ArithmeticFixedDegreeCondition
import P.NumberFieldAbc.FixedDegreeInequality.Index
import P.NumberFieldAbc.FixedDegreeInequality.ValuePos
import P.NumberFieldAbc.FixedDegreeInequality.ZeroLeOne
import P.NumberFieldAbc.FixedDegreeInequality.EquivPerm
import P.NumberFieldAbc.FixedDegreeInequality.MatrixSubring
import P.NumberFieldAbc.FixedDegreeInequality.OneIdentityMatrix

noncomputable section
namespace Arithmetic.FixedDegree
open NumberField Matrix
open scoped Classical

namespace NumberFieldFinitePlaceCondition_15

theorem prodEqRelIndex {G G' : Type*} [AddGroup G] [AddGroup G'] (H K : AddSubgroup G)
    (H' K' : AddSubgroup G') :
    (H.prod H').relIndex (K.prod K') = H.relIndex K * H'.relIndex K' := by
  let f : (K.prod K') →+ K × K' :=
    { toFun := fun x => (⟨x.1.1, x.2.1⟩, ⟨x.1.2, x.2.2⟩)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hf : Function.Surjective f := fun p => ⟨⟨(p.1.1, p.2.1), p.1.2, p.2.2⟩, rfl⟩
  have hc : (H.prod H').addSubgroupOf (K.prod K') =
      ((H.addSubgroupOf K).prod (H'.addSubgroupOf K')).comap f := by
    ext x
    simp [f, AddSubgroup.mem_addSubgroupOf, AddSubgroup.mem_prod]
  rw [AddSubgroup.relIndex, AddSubgroup.relIndex, AddSubgroup.relIndex, hc,
    AddSubgroup.index_comap_of_surjective _ hf, AddSubgroup.index_prod]

def toFunTail (F : Type) [Field F] (n : ℕ) : (Fin (n + 1) → F) ≃+ (Fin 1 → F) × (Fin n → F) where
  toFun a := (fun _ => a 0, Fin.tail a)
  invFun p := Fin.cons (p.1 0) p.2
  left_inv a := Fin.cons_self_tail a
  right_inv p := by
    ext i
    · simp [Subsingleton.elim i 0]
    · simp
  map_add' _ _ := rfl

variable {F : Type} [Field F] {n : ℕ}

theorem mulIdentity_594 (d : F) (B : Matrix (Fin n) (Fin n) F) (a : Fin (n + 1) → F) :
    (matrixInProof_251 d B *ᵥ a) 0 = d * a 0 := by
  simp [matrixInProof_251, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

theorem succEqTail (d : F) (B : Matrix (Fin n) (Fin n) F) (a : Fin (n + 1) → F)
    (i : Fin n) : (matrixInProof_251 d B *ᵥ a) i.succ = (B *ᵥ Fin.tail a) i := by
  simp [matrixInProof_251, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.tail]

variable [NumberField F]

theorem addEqProd (w : FinitePlace F) :
    addSubgroupInProof_17 (n + 1) w = ((addSubgroupInProof_17 1 w).prod (addSubgroupInProof_17 n w)).comap (toFunTail F n) := by
  ext a
  rw [AddSubgroup.mem_comap, AddSubgroup.mem_prod]
  change (∀ k, w (a k) ≤ 1) ↔ (∀ _ : Fin 1, w (a 0) ≤ 1) ∧ ∀ k, w (Fin.tail a k) ≤ 1
  simp [Fin.forall_fin_succ, Fin.tail]

theorem prodIdentity_85 (w : FinitePlace F) (d : F)
    (B : Matrix (Fin n) (Fin n) F) :
    addSubgroupInProof_19 w (matrixInProof_251 d B) =
      ((addSubgroupInProof_19 w !![d]).prod (addSubgroupInProof_19 w B)).comap (toFunTail F n) := by
  ext a
  rw [AddSubgroup.mem_comap, AddSubgroup.mem_prod]
  change (∀ k, w ((matrixInProof_251 d B *ᵥ a) k) ≤ 1) ↔
    (∀ k, w ((!![d] *ᵥ fun _ : Fin 1 => a 0) k) ≤ 1) ∧ ∀ k, w ((B *ᵥ Fin.tail a) k) ≤ 1
  simp only [Fin.forall_fin_succ, mulIdentity_594, succEqTail]
  simp [Matrix.mulVec, dotProduct]

end NumberFieldFinitePlaceCondition_15

theorem unfoldRelIndex : NumberFieldFinitePlaceCondition_15 := by
  intro F _ _ n w d B
  unfold equivFinInfinitePlace
  change (addSubgroupInProof_17 (n + 1) w).relIndex (addSubgroupInProof_19 w (matrixInProof_251 d B)) =
    (addSubgroupInProof_17 1 w).relIndex (addSubgroupInProof_19 w !![d]) * (addSubgroupInProof_17 n w).relIndex (addSubgroupInProof_19 w B)
  rw [NumberFieldFinitePlaceCondition_15.addEqProd, NumberFieldFinitePlaceCondition_15.prodIdentity_85,
    AddSubgroup.comap_equiv_eq_map_symm, AddSubgroup.comap_equiv_eq_map_symm,
    AddSubgroup.relIndex_map_map_of_injective _ _ (NumberFieldFinitePlaceCondition_15.toFunTail F n).symm.injective,
    NumberFieldFinitePlaceCondition_15.prodEqRelIndex]

end Arithmetic.FixedDegree

end

noncomputable section
namespace Arithmetic.FixedDegree
open NumberField Matrix
open scoped Classical

namespace CharZeroMvPolynomialCondition_14

variable {F : Type} [Field F] [NumberField F] (w : FinitePlace F) {n : ℕ}

theorem mulLeOne_7 {A B : Matrix (Fin n) (Fin n) F} (hA : ∀ i k, w (A i k) ≤ 1)
    (hB : ∀ i k, w (B i k) ≤ 1) (i k : Fin n) : w ((A * B) i k) ≤ 1 := by
  rw [Matrix.mul_apply]
  refine Finset.sum_induction _ (fun x => w x ≤ 1)
    (fun a b ha hb => (FinitePlace.add_le w a b).trans (max_le ha hb)) (by simp) fun j _ => ?_
  rw [map_mul]
  exact (mul_le_mul (hA i j) (hB j k) (apply_nonneg w _) zero_le_one).trans_eq (one_mul 1)

theorem detCondition_7 {U V : Matrix (Fin n) (Fin n) F} (hU : DetCondition_4 w U)
    (hV : DetCondition_4 w V) : DetCondition_4 w (U * V) :=
  ⟨mulLeOne_7 w hU.1 hV.1, by rw [det_mul, map_mul, hU.2, hV.2, one_mul]⟩

theorem detConditionToPEquiv (σ : Equiv.Perm (Fin n)) :
    DetCondition_4 w (σ.toPEquiv.toMatrix : Matrix (Fin n) (Fin n) F) := by
  refine ⟨fun i k => ?_, ?_⟩
  · rw [PEquiv.toMatrix_apply]
    split_ifs <;> simp
  · have h := det_permutation (R := F) σ
    simp only [Equiv.Perm.permMatrix] at h
    rw [h]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs]

def matrixInProof_585 (c : Fin (n + 1) → F) : Matrix (Fin (n + 1)) (Fin (n + 1)) F :=
  Matrix.of fun i j => if i = j then 1 else if j = 0 then c i else 0

def matrixInProof_292 (c : Fin (n + 1) → F) : Matrix (Fin (n + 1)) (Fin (n + 1)) F :=
  Matrix.of fun i j => if i = j then 1 else if i = 0 then c j else 0

theorem detConditionMatrix_3 (c : Fin (n + 1) → F) (hc : ∀ i, w (c i) ≤ 1) :
    DetCondition_4 w (matrixInProof_585 c) := by
  refine ⟨fun i k => ?_, ?_⟩
  · simp only [matrixInProof_585, of_apply]
    split_ifs <;> simp [hc]
  · rw [det_of_isLowerTriangular]
    · simp [matrixInProof_585]
    · intro i j hij
      have hij' : i < j := hij
      have hj : j ≠ 0 := by rintro rfl; exact absurd hij' (Fin.not_lt_zero _)
      simp [matrixInProof_585, hij'.ne, hj]

theorem detConditionMatrix (c : Fin (n + 1) → F) (hc : ∀ i, w (c i) ≤ 1) :
    DetCondition_4 w (matrixInProof_292 c) := by
  refine ⟨fun i k => ?_, ?_⟩
  · simp only [matrixInProof_292, of_apply]
    split_ifs <;> simp [hc]
  · rw [det_of_isUpperTriangular]
    · simp [matrixInProof_292]
    · intro i j hij
      have hij' : j < i := hij
      have hi : i ≠ 0 := by rintro rfl; exact absurd hij' (Fin.not_lt_zero _)
      simp [matrixInProof_292, hij'.ne', hi]

theorem detConditionMatrix_2 : DetCondition_4 w (1 : Matrix (Fin n) (Fin n) F) := by
  refine ⟨fun i k => ?_, by simp⟩
  rw [one_apply]
  split_ifs <;> simp

theorem mulLeOne_12 {a b p : F} (ha : w a ≤ 1) (hb : w b ≤ w p) :
    w (a * b / p) ≤ 1 := by
  rw [mul_div_assoc, map_mul, map_div₀]
  exact (mul_le_mul ha (div_le_one_of_le₀ hb (apply_nonneg w _)) (by positivity)
    zero_le_one).trans_eq (one_mul 1)

omit [NumberField F] in
theorem matrixIdentity_752 (C : Matrix (Fin (n + 1)) (Fin (n + 1)) F) (hp : C 0 0 ≠ 0) :
    matrixInProof_585 (fun i => -(C i 0 / C 0 0)) * C * matrixInProof_292 (fun k => -(C 0 k / C 0 0)) =
      matrixInProof_251 (C 0 0)
        (Matrix.of fun i k => C i.succ k.succ - C i.succ 0 * C 0 k.succ / C 0 0) := by
  have h0 : ∀ j : Fin n, ((0 : Fin (n + 1)) = j.succ) ↔ False :=
    fun j => ⟨fun h => Fin.succ_ne_zero j h.symm, False.elim⟩
  ext i k
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun k => ?_) k <;>
    simp [Matrix.mul_apply, Fin.sum_univ_succ, matrixInProof_585, matrixInProof_292, matrixInProof_251,
      Fin.succ_ne_zero, h0] <;>
    field_simp <;> ring

end CharZeroMvPolynomialCondition_14

open CharZeroMvPolynomialCondition_14 in
theorem existsMaxTransEq : CharZeroMvPolynomialCondition_14 := by
  intro F _ _ n w B hB
  obtain ⟨⟨i₀, k₀⟩, hmax⟩ :=
    Finite.exists_max fun x : Fin (n + 1) × Fin (n + 1) => w (B x.1 x.2)
  by_cases hz : B i₀ k₀ = 0
  · have hB0 : ∀ i k, B i k = 0 := fun i k => by
      by_contra h
      have := (hmax (i, k)).trans_eq (by simp [hz] : w (B i₀ k₀) = 0)
      exact absurd (FinitePlace.pos_iff.2 h) (not_lt.2 this)
    refine ⟨1, 1, 0, 0, detConditionMatrix_2 w, detConditionMatrix_2 w, ?_, fun _ _ => by simp⟩
    ext i k
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun k => ?_) k <;>
      simp [matrixInProof_251, hB0]
  set σ : Equiv.Perm (Fin (n + 1)) := Equiv.swap 0 i₀
  set τ : Equiv.Perm (Fin (n + 1)) := Equiv.swap 0 k₀
  set C := σ.toPEquiv.toMatrix * B * τ.toPEquiv.toMatrix with hCdef
  have hC : ∀ i k, C i k = B (σ i) (τ k) := fun i k => by
    simp [hCdef, PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv, τ]
  have hC0Impl : C 0 0 = B i₀ k₀ := by simp [hC, σ, τ]
  have hCmax : ∀ i k, w (C i k) ≤ w (C 0 0) := fun i k => by
    rw [hC, hC0Impl]; exact hmax (σ i, τ k)
  have hIsIntegralEqIsIntegralAlgebraMap : ∀ i k, w (C i k) ≤ 1 := fun i k => by rw [hC]; exact hB _ _
  have hp : C 0 0 ≠ 0 := hC0Impl ▸ hz
  have hquot : ∀ i k, w (-(C i k / C 0 0)) ≤ 1 := fun i k => by
    rw [map_neg_eq_map, map_div₀]
    exact div_le_one_of_le₀ (hCmax i k) (apply_nonneg w _)
  refine ⟨matrixInProof_585 (fun i => -(C i 0 / C 0 0)) * σ.toPEquiv.toMatrix,
    τ.toPEquiv.toMatrix * matrixInProof_292 (fun k => -(C 0 k / C 0 0)), C 0 0,
    Matrix.of fun i k => C i.succ k.succ - C i.succ 0 * C 0 k.succ / C 0 0,
    detCondition_7 w (detConditionMatrix_3 w _ fun i => hquot i 0) (detConditionToPEquiv w σ),
    detCondition_7 w (detConditionToPEquiv w τ) (detConditionMatrix w _ fun k => hquot 0 k), ?_,
    fun i k => ?_⟩
  · rw [← matrixIdentity_752 C hp, hCdef]
    simp only [Matrix.mul_assoc]
  · rw [of_apply, sub_eq_add_neg]
    refine (FinitePlace.add_le w _ _).trans (max_le (hIsIntegralEqIsIntegralAlgebraMap _ _) ?_)
    rw [map_neg_eq_map]
    exact mulLeOne_12 w (hIsIntegralEqIsIntegralAlgebraMap _ _) (hCmax _ _)

end Arithmetic.FixedDegree

end

noncomputable section
namespace Arithmetic.FixedDegree
open NumberField Matrix
open scoped Classical

namespace ArithmeticFixedDegreeCondition_20

variable {F ι : Type} [Field F] {n : ℕ}

theorem sumLeOne_8 [NumberField F] (w : FinitePlace F) (c b : Fin n → F) (hc : ∀ r, w (c r) ≤ 1)
    (hb : ∀ r, w (b r) ≤ 1) : w (∑ r, c r * b r) ≤ 1 := by
  refine Finset.sum_induction _ (fun x => w x ≤ 1) (fun x y hx hy => ?_) (by simp) ?_
  · exact (FinitePlace.add_le w x y).trans (max_le hx hy)
  · intro r _
    rw [map_mul]
    simpa using mul_le_mul (hc r) (hb r) (by positivity) zero_le_one

theorem submatrixIdentity_15 (N : Matrix ι (Fin n) F) (τ : Fin n → ι) (l : ι) (c : Fin n → F)
    (hc : ∀ k, N l k = ∑ r, c r * N (τ r) k) (a : Fin n → F) :
    (N *ᵥ a) l = ∑ r, c r * (N.submatrix τ id *ᵥ a) r := by
  simp only [mulVec, dotProduct, submatrix_apply, id, hc, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun k _ => by ring

end ArithmeticFixedDegreeCondition_20

open ArithmeticFixedDegreeCondition_20 in
theorem injectiveMulVec_7 : ArithmeticFixedDegreeCondition_20 := by
  intro hInj localizationInProof F ι _ _ _ _ n M Φ w hM hdetImpl hint
  have hN : Function.Injective (Φ w * M).mulVec := by
    intro a b hab
    rw [← mulVec_mulVec, ← mulVec_mulVec] at hab
    exact hM ((mulVec_injective_iff_isUnit.mpr
      ((isUnit_iff_isUnit_det _).mpr (Ne.isUnit hdetImpl))) hab)
  obtain ⟨τ, hτ, hmax, hrows⟩ := localizationInProof F ι w.1 n (Φ w * M) (hInj F ι n _ hN)
  refine ⟨τ, hτ, hmax, ?_⟩
  ext a
  simp only [defsInProof, Finset.mem_singleton, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun r => h1 w rfl (τ r), h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨?_, h2⟩
    intro v hvImpl l
    rw [hvImpl]
    obtain ⟨c, hc, hclImpl⟩ := hrows l
    rw [submatrixIdentity_15 _ τ l c hclImpl a]
    exact sumLeOne_8 w c _ hc h1

end Arithmetic.FixedDegree

end

noncomputable section
namespace Arithmetic.FixedDegree
open NumberField Matrix

theorem hboundSubmatrix : ArithmeticFixedDegreeCondition_19 := by
  intro argumentInProof_33 cardFinset_2 F ι _ _ _ _ n M Φ G w o hG hinj hdetImpl hint hbound
  obtain ⟨τ, hτ, -, hsetImpl⟩ := argumentInProof_33 F ι n M Φ w hinj hdetImpl hint
  have injectiveIndex_3 := cardFinset_2 F n ((Φ w * M).submatrix τ id) w G (hG.trans hsetImpl) hτ
    (fun i k => hint (τ i) k)
  have hpos : 0 < w ((Φ w * M).submatrix τ id).det := FinitePlace.pos_iff.mpr hτ
  calc Real.exp (-o) = (Real.exp o)⁻¹ := Real.exp_neg o
    _ ≤ (w ((Φ w * M).submatrix τ id).det)⁻¹ := inv_anti₀ hpos (hbound τ)
    _ ≤ _ := injectiveIndex_3

end Arithmetic.FixedDegree

end

noncomputable section
namespace Arithmetic.FixedDegree
open NumberField Matrix NumberFieldMatrixCondition_7

namespace NumberFieldMatrixCondition_18

variable {F ι : Type} [Field F] [NumberField F] [Fintype ι] {n : ℕ}

omit [Fintype ι] in
theorem oneBound_76 (w : FinitePlace F) (A : Matrix ι (Fin n) F) (a : Fin n → F)
    (hA : ∀ l k, w (A l k) ≤ 1) (ha : ∀ k, w (a k) ≤ 1) (l : ι) : w ((A *ᵥ a) l) ≤ 1 := by
  simp only [Matrix.mulVec, dotProduct]
  refine sumLeOne w _ _ fun k _ => ?_
  rw [map_mul]
  simpa using mul_le_mul (hA l k) (ha k) (apply_nonneg w _) zero_le_one

theorem evalIdentity_77 {M : Matrix ι (Fin n) F} {Φ : FinitePlace F → Matrix ι ι F}
    (h : ∀ k, Pi.single k 1 ∈ addSubgroupInProof_7 M Φ) (w : FinitePlace F) (l : ι) (k : Fin n) :
    w ((Φ w * M) l k) ≤ 1 := by
  have hk : ∀ (w : FinitePlace F) l, w (((Φ w * M) *ᵥ Pi.single k 1) l) ≤ 1 := h k
  simpa [Matrix.mulVec_single_one] using hk w l

def monicCondition_3 (x : F) (hx : IsIntegral ℤ x) : 𝓞 F := ⟨x, (mem_integralClosure_iff ℤ F).2 hx⟩

omit [NumberField F] in
@[simp] theorem monicConditionEqX (x : F) (hx : IsIntegral ℤ x) : (monicCondition_3 x hx : F) = x := rfl

theorem addSubgroupNeZero (G : AddSubgroup (Fin n → F)) (N : ℕ) (hN : 0 < N)
    (hG : ∀ a ∈ G, ∀ k, IsIntegral ℤ ((N : F) * a k)) :
    ((addSubgroupInProof_13 F n).addSubgroupOf G).index ≠ 0 := by
  let I : Ideal (𝓞 F) := Ideal.span {(N : 𝓞 F)}
  have hI : I ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact_mod_cast hN.ne'
  have : Finite (𝓞 F ⧸ I) := I.finiteQuotientOfFreeOfNeBot hI
  let f : G →+ (Fin n → 𝓞 F ⧸ I) :=
    { toFun := fun a k => Ideal.Quotient.mk I (monicCondition_3 ((N : F) * a.1 k) (hG a.1 a.2 k))
      map_zero' := by
        funext k
        simp only [AddSubgroup.coe_zero, Pi.zero_apply, mul_zero]
        exact (Ideal.Quotient.mk I).map_zero
      map_add' := fun a b => by
        funext k
        refine (congrArg (Ideal.Quotient.mk I) ?_).trans (map_add _ _ _)
        exact RingOfIntegers.ext (by simp [mul_add]) }
  have hkerImpl : f.ker ≤ (addSubgroupInProof_13 F n).addSubgroupOf G := by
    intro a ha
    rw [AddSubgroup.mem_addSubgroupOf]
    intro k
    have hk := congr_fun ((AddMonoidHom.mem_ker).1 ha) k
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 hk)
    have hc' : ((monicCondition_3 _ (hG a.1 a.2 k) : 𝓞 F) : F) = (((N : 𝓞 F) * c : 𝓞 F) : F) :=
      congrArg _ hc
    rw [monicConditionEqX] at hc'
    push_cast at hc'
    have hN' : (N : F) ≠ 0 := by exact_mod_cast hN.ne'
    rw [mul_left_cancel₀ hN' hc']
    exact RingOfIntegers.isIntegral_coe c
  have hf : f.ker.index ≠ 0 := by
    rw [AddSubgroup.index_ker]
    exact Nat.card_ne_zero.2 ⟨inferInstance, inferInstance⟩
  exact ne_zero_of_dvd_ne_zero hf (AddSubgroup.index_dvd_of_le hkerImpl)

end NumberFieldMatrixCondition_18

open NumberFieldMatrixCondition_18 in
theorem hunitHG : NumberFieldMatrixCondition_18 := by
  intro F ι _ _ _ _ n M Φ S T G G' hst hunit hG hG'
  refine ⟨fun a ha => ?_, fun a ha => ?_, ?_⟩
  · have ha' : ∀ k, IsIntegral ℤ (a k) := ha
    rw [← SetLike.mem_coe, hG']
    refine ⟨fun w _ l => oneBound_76 w _ a (evalIdentity_77 hunit w) ?_ l,
      fun w _ k => oneBound_12 w (ha' k)⟩
    exact fun k => oneBound_12 w (ha' k)
  · rw [← SetLike.mem_coe, hG'] at ha
    rw [← SetLike.mem_coe, hG]
    intro w l
    by_cases hw : w ∈ T
    · exact ha.1 w hw l
    · exact oneBound_76 w _ a (evalIdentity_77 hunit w) (ha.2 w hw) l
  · obtain ⟨N, hN, hden⟩ := aIdentityInlInr F ι n M Φ S hst
    refine addSubgroupNeZero G N hN fun a ha k => hden a ?_ k
    rw [← hG]
    exact ha

end Arithmetic.FixedDegree

end

noncomputable section
namespace Arithmetic.FixedDegree
open NumberField Module Matrix
open scoped Classical

namespace NumberFieldMatrixCondition_14
open NumberFieldMatrixCondition_7
variable {F : Type} [Field F] [NumberField F] {n : ℕ}

theorem iffIff_6 (w : FinitePlace F) (B : Matrix (Fin n) (Fin n) F) (a : Fin n → F) :
    a ∈ addSubgroupInProof_19 w B ↔ ∀ k, w ((B *ᵥ a) k) ≤ 1 := Iff.rfl

theorem oneBound_76 (w : FinitePlace F) (B : Matrix (Fin n) (Fin n) F)
    (hB : ∀ i k, w (B i k) ≤ 1) (a : Fin n → F) (ha : ∀ k, w (a k) ≤ 1) (r : Fin n) :
    w ((B *ᵥ a) r) ≤ 1 := by
  simp only [Matrix.mulVec, dotProduct]
  refine sumLeOne w _ _ fun k _ => ?_
  rw [map_mul]
  calc w (B r k) * w (a k) ≤ 1 * 1 :=
        mul_le_mul (hB r k) (ha k) (AbsoluteValue.nonneg w.1 _) zero_le_one
    _ = 1 := one_mul 1

theorem memCoeAddSubgroup : ArithmeticFixedDegreeCondition_24 := by
  intro hA locInProof_62 F _ _ n B w G hG hdetImpl hB
  have hRelIndex : ∀ a, a ∈ G ↔ (∀ r, w ((B *ᵥ a) r) ≤ 1) ∧ ∀ v ≠ w, ∀ k, v (a k) ≤ 1 := by
    intro a; rw [← SetLike.mem_coe, hG]; rfl
  have hI : G ⊓ addSubgroupInProof_17 n w = addSubgroupInProof_13 F n := by
    ext a
    simp only [AddSubgroup.mem_inf, hRelIndex]
    constructor
    · rintro ⟨⟨-, h1⟩, h2⟩ k
      refine isIntegralInProof_20 fun v => ?_
      by_cases hvImpl : v = w
      · subst hvImpl; exact h2 k
      · exact h1 v hvImpl k
    · intro ha
      have ha' : ∀ v : FinitePlace F, ∀ k, v (a k) ≤ 1 := fun v k => oneBound_12 v (ha k)
      exact ⟨⟨oneBound_76 w B hB a (ha' w), fun v _ k => ha' v k⟩, ha' w⟩
  have hS : G ⊔ addSubgroupInProof_17 n w = addSubgroupInProof_19 w B := by
    apply le_antisymm
    · refine sup_le (fun a ha => ?_) (fun a ha => ?_)
      · exact ((hRelIndex a).mp ha).1
      · exact oneBound_76 w B hB a ha
    · intro x hx
      choose a ha1Impl ha2Impl using fun k => hA F w (x k)
      have hxa : x - a ∈ addSubgroupInProof_17 n w := fun k => ha1Impl k
      have haG : a ∈ G := by
        refine (hRelIndex a).mpr ⟨fun r => ?_, fun v hvImpl k => ha2Impl k v hvImpl⟩
        have e : B *ᵥ a = B *ᵥ x - B *ᵥ (x - a) := by
          rw [Matrix.mulVec_sub]; abel
        rw [e, Pi.sub_apply, sub_eq_add_neg]
        exact (FinitePlace.add_le w _ _).trans (max_le ((iffIff_6 w B x).mp hx r)
          (by rw [map_neg_eq_map]; exact oneBound_76 w B hB _ hxa r))
      have : x = a + (x - a) := by abel
      rw [this]
      exact AddSubgroup.add_mem_sup haG hxa
  have hcard := locInProof_62 F n w B hdetImpl hB
  rw [← hcard, equivFinInfinitePlace]
  apply le_of_eq
  change ((addSubgroupInProof_17 n w).relIndex (addSubgroupInProof_19 w B) : ℝ) = ((addSubgroupInProof_13 F n).relIndex G : ℝ)
  rw [← hS, AddSubgroup.relIndex_sup_right, ← hI, AddSubgroup.inf_relIndex_left]

end NumberFieldMatrixCondition_14

theorem hclosureHoValuePos : NumberFieldMatrixCondition_14 :=
  hclosureHo injectiveMulVecInjectiveOfDetNe
    (eqZeroOrPosInjective valuePos_47 hspanExistsLinearIndependent_2 existsMaxSubmatrix (lamHmono matrixIndexEmbedding)
      (hsingleHunit aIdentityInlInr carrierAddMem hunitHG
        (arithmeticFixedDegree_13 isFractionRingDivSurjective_2 maximalIdealValuation hunitIsUnit unfoldRelIndex
          existsMaxTransEq oneIdentityMatrix NumberFieldMatrixCondition_14.memCoeAddSubgroup hspanExistsLinearIndependent_2
          existsMaxSubmatrix injectiveMulVec_7 hboundSubmatrix)
        defsMemCoe submoduleSpanInProof_12) finrankLogDiscr)

end Arithmetic.FixedDegree

end
