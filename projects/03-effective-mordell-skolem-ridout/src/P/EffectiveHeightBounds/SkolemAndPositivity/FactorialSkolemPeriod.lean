import P.EffectiveHeightBounds.SkolemAndPositivity.ClassDichotomyEffectivePositivity
import P.EffectiveHeightBounds.SkolemAndPositivity.RecSeqLast
import P.EffectiveHeightBounds.SkolemAndPositivity.MulCommMapMul
import P.EffectiveHeightBounds.SkolemAndPositivity.HcardCard
import P.EffectiveHeightBounds.SkolemAndPositivity.ArithmeticRoth
import P.EffectiveHeightBounds.SkolemAndPositivity.RevRevMonic
import P.EffectiveHeightBounds.SkolemAndPositivity.HkillLin
import P.EffectiveHeightBounds.SkolemAndPositivity.ComputableComputableGt
import P.EffectiveHeightBounds.SkolemAndPositivity.TorsionOrderTorsionOrderPos

noncomputable section

namespace Arithmetic.Roth.Positivity

open Arithmetic.Roth.Subspace Polynomial

theorem recurrenceCharPolyEqK_2 {k : ℕ} (a : Fin k → ℤ) :
    (recurrenceCharPoly a).Monic ∧ (recurrenceCharPoly a).natDegree = k := by
  have hlt := degree_sum_fin_lt (fun i : Fin k => (a i : ℚ))
  refine ⟨monic_X_pow_sub hlt, ?_⟩
  unfold recurrenceCharPoly
  apply natDegree_eq_of_degree_eq_some
  rw [degree_sub_eq_left_of_degree_lt (by rwa [degree_X_pow]), degree_X_pow]

theorem revEqRecurrenceCharPoly {k : ℕ} (a : Fin k → ℤ) (F : Type*) [Field F] [CharZero F] :
    (revInProof_2 k fun i => a (Fin.rev i)).map (Int.castRingHom F) =
      (recurrenceCharPoly a).map (algebraMap ℚ F) := by
  unfold revInProof_2 recurrenceCharPoly
  simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sum,
    Polynomial.map_mul, Polynomial.map_C, eq_intCast, map_intCast]
  congr 1
  exact Fintype.sum_equiv Fin.revPerm _ _ fun i => by simp

theorem revConditionGt {k : ℕ} {a : Fin k → ℤ} {u : ℕ → ℤ} (h : IsLinearRecurrence a u)
    (R : Type*) [CommRing R] : RevCondition k (fun i => a (Fin.rev i)) fun m => (u m : R) := by
  intro m
  simp only
  rw [h m]
  push_cast
  exact Fintype.sum_equiv Fin.revPerm _ _ fun i => by simp

theorem torsionBoundBound_2 {a b : ℕ} (h : a ≤ b) : torsionBound a ≤ torsionBound b := by
  unfold torsionBound
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · obtain rfl : a = 0 := by omega
    exact le_rfl
  · calc (2 * a) ^ (a + 1) ≤ (2 * b) ^ (a + 1) := Nat.pow_le_pow_left (by omega) _
      _ ≤ (2 * b) ^ (b + 1) := Nat.pow_le_pow_right (by omega) (by omega)

theorem skolemPeriodEqOne {K : Type} [Field K] [NumberField K] {k : ℕ}
    (hK : Module.finrank ℚ K ≤ k.factorial) {ζ : K} (hζ : ∃ m : ℕ, 0 < m ∧ ζ ^ m = 1) :
    ζ ^ skolemPeriod k = 1 := by
  obtain ⟨L, hL0Impl, hBlockTriangularEqBy, hkill⟩ := torsionOrderTorsionOrderPos K
  obtain ⟨d, hd⟩ := Nat.dvd_factorial hL0Impl (hBlockTriangularEqBy.trans (torsionBoundBound_2 hK))
  rw [skolemPeriod, hd, pow_mul, hkill ζ hζ, one_pow]

theorem finrankEqFactorial {k H : ℕ} {a : Fin k → ℤ} {u : ℕ → ℤ}
    (hu : IsRecurrence k H a u) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (σ : K →+* ℂ) (τ : K →+* K) (n : ℕ)
      (α : Fin n → K) (μ : Fin n → ℕ) (D : K) (P : Fin n → K[X]),
      Module.finrank ℚ K ≤ k.factorial ∧ (∀ x, σ (τ x) = starRingEnd ℂ (σ x)) ∧
      Function.Injective α ∧ (∀ i, α i ≠ 0) ∧ (∀ i, IsIntegralCondition (H + 1) (α i)) ∧
      ∑ i, μ i = k ∧ (∀ i, 0 < μ i) ∧ (∀ i, ∃ j, α j = τ (α i) ∧ μ j = μ i) ∧ D ≠ 0 ∧
      IsIntegralCondition (factorialInProof_57 k H) D ∧ (∀ i, (P i).natDegree < μ i) ∧
      (∀ i j, IsIntegralCondition (factorialInProof_57 k H) ((P i).coeff j)) ∧
      ∀ m, D * (u m : K) = expPolySum α P m := by
  classical
  obtain ⟨hrec, h0, ha, hu0⟩ := hu
  obtain ⟨hfm, hfdegImpl⟩ := recurrenceCharPolyEqK_2 a
  set f := recurrenceCharPoly a with hf
  have hsplit : (f.map (algebraMap ℚ ℂ)).Splits := IsAlgClosed.splits _
  let M : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ (f.rootSet ℂ)
  have modMonomialInProof : IsSplittingField ℚ M f := IntermediateField.adjoin_rootSet_isSplittingField hsplit
  have : FiniteDimensional ℚ M := IsSplittingField.finiteDimensional M f
  have : NumberField M := NumberField.mk
  have hdegImpl : Module.finrank ℚ M ≤ k.factorial := by
    rw [(IsSplittingField.algEquiv M f).toLinearEquiv.finrank_eq]
    have : CharZero f.SplittingField :=
      charZero_of_injective_algebraMap (algebraMap ℚ f.SplittingField).injective
    have splitsMinpoly : (f.map (algebraMap ℚ f.SplittingField)).Splits := SplittingField.splits f
    have : Fact ((f.map (algebraMap ℚ f.SplittingField)).Splits) := ⟨splitsMinpoly⟩
    have : IsGalois ℚ f.SplittingField := { }
    have h1 : Nat.card f.Gal = Module.finrank ℚ f.SplittingField :=
      IsGalois.card_aut_eq_finrank ℚ f.SplittingField
    rw [← h1]
    calc Nat.card f.Gal ≤ Nat.card (Equiv.Perm (f.rootSet f.SplittingField)) :=
          Nat.card_le_card_of_injective _ (Polynomial.Gal.galActionHom_injective f _)
      _ = (Nat.card (f.rootSet f.SplittingField)).factorial := Nat.card_perm
      _ ≤ k.factorial := Nat.factorial_le (by
          rw [← hfdegImpl, Nat.card_coe_set_eq]; exact ncard_rootSet_le f _)
  let c : ℂ →ₐ[ℚ] ℂ := (starRingEnd ℂ).toRatAlgHom
  have hconj : ∀ x ∈ M, starRingEnd ℂ x ∈ M := by
    intro x hx
    have hmapImpl : M.map c ≤ M := by
      change (IntermediateField.adjoin ℚ (f.rootSet ℂ)).map c ≤ _
      rw [IntermediateField.adjoin_map, IntermediateField.adjoin_le_iff]
      rintro _ ⟨z, hz, rfl⟩
      apply IntermediateField.subset_adjoin
      rw [mem_rootSet] at hz ⊢
      refine ⟨hz.1, ?_⟩
      rw [Polynomial.aeval_algHom_apply, hz.2, map_zero]
    exact hmapImpl ⟨x, hx, rfl⟩
  let σ : M →+* ℂ := (IntermediateField.val M).toRingHom
  let τ : M →+* M := ((starRingEnd ℂ).comp σ).codRestrict M (fun x => hconj _ x.2)
  have hστ : ∀ x, σ (τ x) = starRingEnd ℂ (σ x) := fun x => rfl
  set g := f.map (algebraMap ℚ M) with hg
  have hSplitsEqIsSplittingField : g.Splits := IsSplittingField.splits M f
  have hNatDegreeMapOfLeadingCoeffNeZero : g.natDegree = k := by rw [hg, natDegree_map, hfdegImpl]
  have hMultisetEqNatDegreeEqCardRoots : Multiset.card g.roots = k := by rw [← hSplitsEqIsSplittingField.natDegree_eq_card_roots, hNatDegreeMapOfLeadingCoeffNeZero]
  have hg0 : g ≠ 0 := (hfm.map (algebraMap ℚ M)).ne_zero
  have hgcImpl : (revInProof_2 k fun i => a (Fin.rev i)).map (Int.castRingHom M) = g :=
    revEqRecurrenceCharPoly a M
  have logHeightLeFinrank : ∀ x : M, aeval x (revInProof_2 k fun i => a (Fin.rev i)) = g.eval x := fun x => by
    rw [← hgcImpl]; exact (eval_map_algebraMap _ _).symm
  let S := g.roots.toFinset
  let e := S.equivFin.symm
  let α : Fin S.card → M := fun s => e s
  have hinj : Function.Injective α := Subtype.val_injective.comp e.injective
  have oneLeExpExp : ∀ s, g.eval (α s) = 0 := fun s =>
    (mem_roots hg0).1 (Multiset.mem_toFinset.1 (e s).2)
  have hNeInProof : ∀ s, α s ≠ 0 := fun s h => by
    have := oneLeExpExp s
    rw [h, ← coeff_zero_eq_eval_zero, hg, coeff_map] at this
    exact h0 ((map_eq_zero_iff _ (algebraMap ℚ M).injective).1 this)
  have hLogEqBy_14 : ∀ s, IsIntegralCondition (H + 1) (α s) := fun s =>
    revRevMonic M k H _ (fun i => ha _) (α s) (by rw [logHeightLeFinrank]; exact oneLeExpExp s)
  let μ : Fin S.card → ℕ := fun s => g.roots.count (α s)
  have hμ : ∑ s, μ s = k := by
    rw [← hMultisetEqNatDegreeEqCardRoots, ← Multiset.toFinset_sum_count_eq,
      ← Finset.sum_coe_sort S (fun b => g.roots.count b)]
    exact Equiv.sum_comp e (fun b : S => g.roots.count (b : M))
  have hMinpolyIdentity_3 : ∀ s, 0 < μ s := fun s => Multiset.count_pos.2 (Multiset.mem_toFinset.1 (e s).2)
  obtain ⟨D, P, hD, hDb, hNatDegreeLeN, hPc, hPe⟩ := hcardCard_6 arithmeticRoth_50 M k H _ α
    μ (fun i : Fin k => u i) hinj hNeInProof hLogEqBy_14 hμ (fun i => hu0 i i.2)
  have hSumMemRange : ∀ s, (P s).natDegree < μ s := fun s => by
    by_cases h : P s = 0
    · simp [h, hMinpolyIdentity_3 s]
    · exact (natDegree_lt_iff_degree_lt h).2 (hNatDegreeLeN s)
  have h1 : RevCondition k (fun i => a (Fin.rev i)) fun m => D * (u m : M) := by
    intro m
    have := revConditionGt hrec M m
    simp only at this ⊢
    rw [this, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hexpImpl : ∀ m : ℕ, expPolySum α P m =
      ∑ s, ∑ j ∈ Finset.range (μ s), (P s).coeff j * ((m : M) ^ j * α s ^ m) := by
    intro m
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [eval_eq_sum_range' (hSumMemRange s), Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  have h2 : RevCondition k (fun i => a (Fin.rev i)) (expPolySum α P) := by
    intro m
    simp only [hexpImpl, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j hj => ?_
    have := mulCommMapMul M k (fun i => a (Fin.rev i)) (α s) (μ s) (hNeInProof s)
      (by rw [hgcImpl]; simp only [μ]; rw [count_roots]; exact pow_rootMultiplicity_dvd _ _) j
      (Finset.mem_range.1 hj) m
    simp only at this
    rw [this, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hallImpl := recSeqLast.2 M k (fun i => a (Fin.rev i)) _ _ h1 h2
    (fun m hm => hPe ⟨m, hm⟩)
  have ltAddIffPosRight : g.map τ = g := by
    rw [hg, Polynomial.map_map]
    congr 1
    exact RingHom.ext_rat _ _
  have hEvalIdentity_24 : ∀ x : M, g.eval x = 0 → g.eval (τ x) = 0 := fun x hx => by
    rw [← ltAddIffPosRight, eval_map, eval₂_hom, hx, map_zero]
  have hRootsIdentity_3 : ∀ x : M, g.roots.count (τ x) = g.roots.count x := fun x => by
    have hmapImpl : g.roots.map τ = g.roots := by
      rw [roots_map_of_injective_of_card_eq_natDegree τ.injective (by rw [hMultisetEqNatDegreeEqCardRoots, hNatDegreeMapOfLeadingCoeffNeZero]), ltAddIffPosRight]
    calc g.roots.count (τ x) = (g.roots.map τ).count (τ x) := by rw [hmapImpl]
      _ = g.roots.count x := Multiset.count_map_eq_count' _ _ τ.injective x
  have hEqInProof_51 : ∀ s, ∃ t, α t = τ (α s) ∧ μ t = μ s := fun s => by
    have hm : τ (α s) ∈ S := Multiset.mem_toFinset.2 ((mem_roots hg0).2 (hEvalIdentity_24 _ (oneLeExpExp s)))
    have hα : α (e.symm ⟨τ (α s), hm⟩) = τ (α s) := by simp [α]
    refine ⟨e.symm ⟨τ (α s), hm⟩, hα, ?_⟩
    simp only [μ]
    rw [hα, hRootsIdentity_3]
  exact ⟨M, inferInstance, inferInstance, σ, τ, S.card, α, μ, D, P, hdegImpl, hστ, hinj, hNeInProof, hLogEqBy_14, hμ,
    hMinpolyIdentity_3, hEqInProof_51, hD, hDb, hSumMemRange, hPc, fun m => congrFun hallImpl m⟩


theorem arithmeticRoth_59 {K : Type*} [Field K] {R R' : ℝ} {x : K} (h : R ≤ R')
    (hx : IsIntegralCondition R x) : IsIntegralCondition R' x :=
  ⟨hx.1, fun φ => (hx.2 φ).trans h⟩

theorem expPolySumIdentity {F E : Type*} [Field F] [Field E] (φ : F →+* E) {n : ℕ} (α : Fin n → F)
    (P : Fin n → F[X]) (m : ℕ) :
    φ (expPolySum α P m) = expPolySum (fun i => φ (α i)) (fun i => (P i).map φ) m := by
  unfold expPolySum
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, map_pow, eval_map, ← map_natCast φ m, eval₂_hom]

def factorialSkolemPeriod (k H : ℕ) : ℕ :=
  factorialInProof_57 k H + (H + 1) ^ skolemPeriod k + skolemPeriodFactorial k H

theorem skolemPeriodFactorialPos_2 : IsRecurrenceNumberFieldCondition factorialSkolemPeriod := by
  intro k H a u hu
  obtain ⟨K, _, _, σ, τ, n, α, μ, D, P, hdegImpl, hστ, hinj, hNeInProof, hLogEqBy_14, hμ, hMinpolyIdentity_3, -, hD, hDb, hSumMemRange,
    hPc, hPe⟩ := finrankEqFactorial hu
  refine ⟨K, inferInstance, inferInstance, σ, τ, hdegImpl, hστ, fun r hr => ?_⟩
  have hL : 0 < skolemPeriod k := Nat.factorial_pos _
  have realInProof_88 : ∀ i, μ i ≤ k := fun i =>
    hμ ▸ Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have hnk : n ≤ k := by
    calc n = ∑ _i : Fin n, 1 := by simp
      _ ≤ ∑ i, μ i := Finset.sum_le_sum fun i _ => hMinpolyIdentity_3 i
      _ = k := hμ
  obtain ⟨n', β, Q, -, hβ, hAevalGtElim, -, hLogEqBy_3, hQb, hQe⟩ := hkillLin K k H
    (skolemPeriod k) (factorialInProof_57 k H) n α P hnk hinj hNeInProof hLogEqBy_14
    (fun i => (hSumMemRange i).trans_le (realInProof_88 i)) hPc hL (fun ζ hζ => skolemPeriodEqOne hdegImpl hζ) r hr
  have hB1 : (factorialInProof_57 k H : ℝ) ≤ factorialSkolemPeriod k H := by
    exact_mod_cast (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  have hB2 : (((H + 1) ^ skolemPeriod k : ℕ) : ℝ) ≤ factorialSkolemPeriod k H := by
    exact_mod_cast (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)
  have frameInProof_3 : (arithmeticRoth_31 k H (skolemPeriod k) (factorialInProof_57 k H) : ℝ) ≤
      factorialSkolemPeriod k H := by
    exact_mod_cast Nat.le_add_left _ _
  have hAlgEquivIdentity : σ D ≠ 0 := (map_ne_zero σ).2 hD
  refine ⟨n', β, Q, D, hD, arithmeticRoth_59 hB1 hDb,
    fun i => arithmeticRoth_59 hB2 (hLogEqBy_3 i),
    fun i j => arithmeticRoth_59 frameInProof_3 (hQb i j), ?_, fun i => (map_ne_zero σ).2 (hβ.1 i),
    fun i => ?_, fun m => ?_⟩
  · intro i j h
    by_contra hij
    apply hβ.2 i j hij 1 one_pos
    rw [σ.injective h, pow_one, div_self (hβ.1 j)]
  · exact mul_ne_zero (C_ne_zero.2 (inv_ne_zero hAlgEquivIdentity))
      ((Polynomial.map_ne_zero_iff σ.injective).2 (hAevalGtElim i))
  · have hσ := congrArg σ ((hPe (skolemPeriod k * m + r)).trans (hQe m))
    rw [map_mul, map_intCast, expPolySumIdentity] at hσ
    unfold expPolySum at hσ ⊢
    simp only [eval_mul, eval_C, mul_assoc, ← Finset.mul_sum]
    rw [← hσ, ← mul_assoc, inv_mul_cancel₀ hAlgEquivIdentity, one_mul]

theorem primrecGtPow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := by
  refine (Primrec.nat_rec (f := fun _ : ℕ => 1) (g := fun a p => p.2 * a) (Primrec.const 1)
    (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.snd) Primrec.fst)).of_eq fun a b => ?_
  induction b with
  | zero => rfl
  | succ b ih => simp only [ih, pow_succ]

theorem primrecFactorial_4 : Primrec Nat.factorial := by
  refine (Primrec.nat_rec' (f := id) (g := fun _ : ℕ => 1) (h := fun _ p => (p.1 + 1) * p.2)
    Primrec.id (Primrec.const 1)
    (Primrec.nat_mul.comp (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.const 1))
      (Primrec.snd.comp Primrec.snd))).of_eq fun n => ?_
  induction n with
  | zero => rfl
  | succ n ih => simp only [id, Nat.factorial_succ] at ih ⊢; rw [ih]

theorem computableInProof_29 : Computable₂ factorialSkolemPeriod := by
  have add : ∀ {f g : ℕ × ℕ → ℕ}, Computable f → Computable g → Computable fun p => f p + g p :=
    fun hf hg => Primrec.nat_add.to_comp.comp hf hg
  have mul : ∀ {f g : ℕ × ℕ → ℕ}, Computable f → Computable g → Computable fun p => f p * g p :=
    fun hf hg => Primrec.nat_mul.to_comp.comp hf hg
  have pow : ∀ {f g : ℕ × ℕ → ℕ}, Computable f → Computable g → Computable fun p => f p ^ g p :=
    fun hf hg => primrecGtPow.to_comp.comp hf hg
  have hk : Computable fun p : ℕ × ℕ => p.1 := Computable.fst
  have hH : Computable fun p : ℕ × ℕ => p.2 := Computable.snd
  have hL : Computable fun p : ℕ × ℕ => skolemPeriod p.1 :=
    (computableComputableGt (fun _ _ _ => 0) (fun _ _ => 0) (Computable.const 0)
      (Computable.const 0)).1.comp hk
  have hC : Computable fun p : ℕ × ℕ => factorialInProof_57 p.1 p.2 := by
    unfold factorialInProof_57
    exact mul (primrecFactorial_4.to_comp.comp hk)
      (pow (mul (pow hk hk) (pow (add hH (.const 1)) hk)) hk)
  have hS : Computable fun p : ℕ × ℕ => skolemPeriodFactorial p.1 p.2 := by
    unfold skolemPeriodFactorial arithmeticRoth_31
    exact mul (mul (mul (pow hk (.const 2)) (pow (add hH (.const 1)) hL))
      (pow (mul (.const 2) hL) hk)) hC
  exact add (add hC (pow (add hH (.const 1)) hL)) hS

theorem computableCondition_15 : ComputableCondition_46 :=
  ⟨factorialSkolemPeriod, computableInProof_29, skolemPeriodFactorialPos_2⟩

end Arithmetic.Roth.Positivity
