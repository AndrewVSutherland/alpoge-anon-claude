module
public import P.EffectiveFunctionFields.EffectiveCommutativeAlgebra.SpanGen

@[expose] public section

noncomputable section
namespace Arithmetic.EffectiveAlgebra.Order
open MvPolynomial Arithmetic.V.EffectiveForm

variable (E : FieldCharZeroCharZeroQuotData) {G : ℕ → ℕ}

def elimInProof_136 {g m : ℕ} (z : Fin g → E.K) (j : Fin m → E.K) (d : E.K) :
    (Fin g ⊕ (Fin m × Fin m)) × Fin m → E.K :=
  fun q => Sum.elim (fun k => z k * j q.2) (fun p => if p.1 = q.2 then -d * j p.2 else 0) q.1

theorem elimEqInl_7 {g m : ℕ} (z : Fin g → E.K) (j : Fin m → E.K) (d : E.K)
    (a : Fin g ⊕ (Fin m × Fin m) → E.K) (i : Fin m) :
    ∑ q, a q * elimInProof_136 E z j d (q, i) =
      (∑ k, a (Sum.inl k) * z k) * j i - d * ∑ n, a (Sum.inr (i, n)) * j n := by
  simp only [elimInProof_136, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, mul_ite, mul_zero,
    Fintype.sum_prod_type, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]
  rw [Finset.sum_mul, Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1 <;> exact Finset.sum_congr rfl fun _ _ => by ring

theorem monoMemSubmodule {m : ℕ} {j : Fin m → E.K} {e w : E.K} (he : e ∈ subalgebraInProof_16 E.y)
    (hw : w ∈ Submodule.span (subalgebraInProof_16 E.y) (Set.range j)) : e * w ∈ Submodule.span (subalgebraInProof_16 E.y) (Set.range j) := by
  have h := Submodule.smul_mem _ (⟨e, he⟩ : subalgebraInProof_16 E.y) hw
  simpa [Subalgebra.smul_def] using h

theorem algOfSizeEqMultipliers (hG : ValuationCondition G) (hS : PairFilterLogUpdateCommData G) (hK : FamCardCondition G) {g m s : ℕ} {z : Fin g → E.K}
    {j : Fin m → E.K} {O : Subring E.K} {d : E.K} {J : Set E.K}
    (hO : (O : Set E.K) = Submodule.span (subalgebraInProof_16 E.y) (Set.range z)) (hd0Impl : d ≠ 0)
    (hJImpl : ∀ x, x ∈ J ↔ x ∈ Submodule.span (subalgebraInProof_16 E.y) (Set.range j)) (hDMemJ : d ∈ J) (hXMemO : ∀ x ∈ J, x ∈ O)
    (hs1 : 1 ≤ s) (hτ : Fintype.card E.τ ≤ s) (hgs : g ≤ s) (hms : m ≤ s) (hzs : ∀ k, AlgOfSize s E.y (z k))
    (hjs : ∀ i, AlgOfSize s E.y (j i)) (hds : AlgOfSize s E.y d) :
    ∃ z' : Fin (G (G^[3] s)) → E.K, (∀ r, AlgOfSize (G^[10] s) E.y (z' r)) ∧
      (Submodule.span (subalgebraInProof_16 E.y) (Set.range z') : Set E.K) = multipliersInProof J := by
  classical
  have phiInProof_4 := hS.1.1
  have hR := hS.1.2.1
  have hle : ∀ i k, i ≤ k → G^[i] s ≤ G^[k] s := fun i k hik => hG.powLeSize hik le_rfl
  have hPowEqAeval : ∀ i, AlgOfSize (G s) E.y (E.y i) := (phiInProof_4 E s _ _ hds hds).2.2.2.2.1
  have hy : ∀ n, 1 ≤ n → ∀ i, AlgOfSize (G^[n] s) E.y (E.y i) := fun n hn i =>
    algOfSize (hPowEqAeval i) (hle 1 n hn)
  have hfv : E.FamImpl (G^[3] s) (elimInProof_136 E z j d) := by
    refine ⟨hτ.trans (hle 0 3 (by norm_num)), ?_, ?_⟩
    · simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
      have h1 : m * m ≤ G^[1] s := hG.mulLeMax (i := 0) hms hms
      have h2 : g + m * m ≤ G^[2] s := hG.add_memInProof (hgs.trans (hle 0 1 (by norm_num))) h1
      exact hG.mulLeMax h2 (hms.trans (hle 0 2 (by norm_num)))
    · rintro ⟨k | ⟨i', n⟩, i⟩
      · exact algOfSize (phiInProof_4 E s _ _ (hzs k) (hjs i)).2.1 (hle 1 3 (by norm_num))
      · simp only [elimInProof_136, Sum.elim_inr]
        split_ifs
        · have hnd : AlgOfSize (G s) E.y (-d) := (phiInProof_4 E s _ _ hds hds).2.2.1
          have h := (phiInProof_4 E (G s) _ _ hnd (algOfSize (hjs n) (hle 0 1 (by norm_num)))).2.1
          exact algOfSize h (hle 2 3 (by norm_num))
        · simpa using algOfSize ((phiInProof_4 E s _ _ hds hds).2.2.2.2.2 0 (by simp)) (hle 1 3 (by norm_num))
  have hκ : Fintype.card (Fin g ⊕ (Fin m × Fin m)) ≤ G^[3] s := by
    simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
    have h1 : m * m ≤ G^[1] s := hG.mulLeMax (i := 0) hms hms
    exact (hG.add_memInProof (hgs.trans (hle 0 1 (by norm_num))) h1).trans (hle 2 3 (by norm_num))
  have hfy : E.FamImpl (G^[3] s) E.y :=
    ⟨hτ.trans (hle 0 3 (by norm_num)), hτ.trans (hle 0 3 (by norm_num)), hy 3 (by norm_num)⟩
  obtain ⟨b, hb, aevalElim_16, hallImpl⟩ := aevalIdentity_198 hK E E.y _ hfy hfv hκ
  have hrel : ∀ r i, (d⁻¹ * ∑ k, aeval E.y (b r (Sum.inl k)) * z k) * j i =
      ∑ n, aeval E.y (b r (Sum.inr (i, n))) * j n := fun r i => by
    have h := aevalElim_16 r i
    rw [elimEqInl_7] at h
    rw [mul_assoc, sub_eq_zero.mp h, ← mul_assoc, inv_mul_cancel₀ hd0Impl, one_mul]
  have hz' : ∀ r, AlgOfSize (G^[10] s) E.y (d⁻¹ * ∑ k, aeval E.y (b r (Sum.inl k)) * z k) := fun r => by
    have hβ : ∀ q, AlgOfSize (G^[5] s) E.y (aeval E.y (b r q)) := fun q =>
      algOfSizeAeval hR E (g := G^[4] s) (hy 4 (by norm_num)) (hb r q)
    have hsum := algOfSizeMembership hR E (g := G^[6] s) (fun k =>
      (phiInProof_4 E (G^[5] s) _ _ (hβ (Sum.inl k)) (algOfSize (hzs k) (hle 0 5 (by norm_num)))).2.1)
      (hs1.trans (hle 0 6 (by norm_num)))
    have h8Impl : AlgOfSize (G^[8] s) E.y (∑ k, aeval E.y (b r (Sum.inl k)) * z k) := by
      refine algOfSize hsum ?_
      rw [Fintype.card_fin, show G^[8] s = G (G^[7] s) from Function.iterate_succ_apply' G 7 s]
      exact hG.1 (hG.add_memInProof le_rfl (hgs.trans (hle 0 6 (by norm_num))))
    have hinv := (phiInProof_4 E (G^[8] s) _ _ (algOfSize hds (hle 0 8 (by norm_num))) h8Impl).2.2.2.1
    exact (phiInProof_4 E (G^[9] s) _ _ hinv (algOfSize h8Impl (hle 8 9 (by norm_num)))).2.1
  refine ⟨fun r => d⁻¹ * ∑ k, aeval E.y (b r (Sum.inl k)) * z k, hz', ?_⟩
  ext v
  simp only [SetLike.mem_coe, multipliersInProof, Set.mem_ofPred_eq]
  rw [sumIdentity_332]
  constructor
  · rintro ⟨e, he, rfl⟩ x hx
    obtain ⟨c, hc, rfl⟩ := (sumIdentity_332 E j).mp ((hJImpl x).mp hx)
    rw [hJImpl, Finset.sum_mul]
    refine Submodule.sum_mem _ fun r _ => ?_
    rw [mul_assoc]
    refine monoMemSubmodule E (he r) ?_
    rw [Finset.mul_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [mul_left_comm]
    refine monoMemSubmodule E (hc i) ?_
    rw [hrel]
    exact (sumIdentity_332 E j).mpr ⟨_, fun n => aevalMembership_4 _, rfl⟩
  · intro hvImpl
    obtain ⟨a, ha, hva⟩ := (sumIdentity_98 hO).mp (hXMemO _ (hvImpl d hDMemJ))
    have hjJImpl : ∀ i, j i ∈ J := fun i => (hJImpl _).mpr (Submodule.subset_span ⟨i, rfl⟩)
    choose e he hMatrixMembership using fun i => (sumIdentity_332 E j).mp ((hJImpl _).mp (hvImpl (j i) (hjJImpl i)))
    obtain ⟨f, hf, hsfImpl⟩ := hallImpl (Sum.elim a fun p => e p.1 p.2) (by rintro (k | p) <;> simp [ha, he])
      (fun i => by
        rw [elimEqInl_7]
        simp only [Sum.elim_inl, Sum.elim_inr]
        rw [← hva, ← hMatrixMembership i]
        ring)
    refine ⟨f, hf, ?_⟩
    have hv' : v = d⁻¹ * ∑ k, a k * z k := by rw [← hva]; field_simp
    rw [hv']
    have ha' : ∀ k, a k = ∑ r, f r * aeval E.y (b r (Sum.inl k)) := fun k => by
      have h := hsfImpl (Sum.inl k)
      simpa using h
    have hsum : ∑ k, a k * z k = ∑ r, f r * ∑ k, aeval E.y (b r (Sum.inl k)) * z k := by
      simp_rw [ha']
      exact sumIdentity_349 E f _ z
    rw [hsum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    ring

end Arithmetic.EffectiveAlgebra.Order
