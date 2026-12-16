module

public import P.Framework.FlatPrimeFunctionals.ConvexHullPerimeters.SubsetConvexHullLast

@[expose] public section

open Finset
set_option warn.classDefReducibility false
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.ArbitraryCatTheory
variable {ρ κ Ω : Type} {E : Finset ℝ} {I : Finset BinaryIndex} {j : ℕ} {L : ℝ}

def cMFieldProperties_5 (x : κ → PartitionPath BinaryIndex) (I : Finset BinaryIndex) (E : Finset ℝ) (j : ℕ) : SetoidCarrier_2 κ E (UniformDyadicSample I j)
  | none => ⊥
  | some q => Setoid.ker (UniformDyadicSample.lab (x q.1 q.2))

def cMFieldProperties_7 (R : SetoidCarrier_2 κ E Ω) (x' : PartitionPath BinaryIndex) (I : Finset BinaryIndex) (j : ℕ) :
    SetoidCarrier_2 κ E (Ω × UniformDyadicSample I j) := fun q =>
  (R q).prod (cMFieldProperties_5 (fun _ => x') I E j q)

theorem powLeLog_25 (hj : #I ≤ j) :
    submoduleRatFunc I j * derivMemW j ^ 2 ≤ 2 * Real.log (Fintype.card (MatrixAckData I)) := by
  have := UniformDyadicSample.nonempty_of_isPushforward hj
  have hc : Fintype.card (UniformDyadicSample I j) ≤ Fintype.card (MatrixAckData I) ^ 2 ^ j :=
    (Fintype.card_le_of_injective (fun ω : UniformDyadicSample I j => ω.1) fun _ _ h => Subtype.ext h).trans_eq
      (by simp)
  have hL : submoduleRatFunc I j ≤ ((2 ^ j : ℕ) : ℝ) * Real.log (Fintype.card (MatrixAckData I)) := by
    rw [submoduleRatFunc, ← Real.log_pow]
    exact Real.log_le_log (by exact_mod_cast Fintype.card_pos) (by exact_mod_cast hc)
  rw [derivMemW, Real.sq_sqrt (by positivity)]
  push_cast at hL
  calc submoduleRatFunc I j * (2 / 2 ^ j) ≤ 2 ^ j * Real.log (Fintype.card (MatrixAckData I)) * (2 / 2 ^ j) := by gcongr
    _ = _ := by field_simp

variable {n : ℕ} {e : Fin (n + 1) → ℝ} {x' : PartitionPath BinaryIndex}

theorem tendstoGtLog_7 (he : CoeffCondition E n e) (hx : x'.IsNonnegativeFiltration) (hE : RenamingCondition_2 x' E) (hj : #I ≤ j) :
    ∃ (N : Fin (n + 1) → ℕ) (fr : UniformDyadicSample I j ≃ ∀ k, Fin (N k)),
      (∀ (q : Option (κ × E)) ω ω', cMFieldProperties_5 (fun _ => x') I E j q ω ω' ↔
        ∀ k, inlInr_44 q ∈ rootIff_4 E (e k) → fr ω k = fr ω' k) ∧
      ∑ k, e k * derivMemW j / 2 * Real.log (N k) = ioiLogUniv x' I j := by
  obtain ⟨⟨I', hI⟩, h0⟩ := hx
  set Y : Fin (n + 2) → SamplePartition BinaryIndex := Fin.snoc (fun k => x' (e k)) ⊤
  have hSubgroupZModEqSubmodule : Monotone Y := by
    intro a b hab
    induction b using Fin.lastCases with
    | last => simp [Y]
    | cast b =>
      induction a using Fin.lastCases with
      | last => exact absurd hab (not_le.2 (Fin.castSucc_lt_last b))
      | cast a =>
        simpa [Y] using hI.mono (he.mono.monotone (Fin.castSucc_le_castSucc_iff.1 hab))
  obtain ⟨N, fr, hN, hfr⟩ := derivationIdentity hj Y hSubgroupZModEqSubmodule
    (by rw [show (0 : Fin (n + 2)) = Fin.castSucc 0 from rfl]; simp [Y, he.zero, h0 0 le_rfl])
    (by simp [Y])
  refine ⟨N, fr, ?_, ?_⟩
  · rintro (_ | ⟨i, a⟩) ω ω'
    · change (⊥ : Setoid (UniformDyadicSample I j)) ω ω' ↔ _
      simp only [Setoid.bot_def]
      rw [← fr.injective.eq_iff, funext_iff]
      simp [inlInr_44, inlMemRootIff]
    · obtain ⟨α, -, hα⟩ := mem_image.1 (show (a : ℝ) ∈ univ.image fun α : Fin n => e α.succ by
        rw [he.image]; exact a.2)
      have h := hfr α.succ.castSucc ω ω'
      simp only [Y, Fin.snoc_castSucc] at h
      change UniformDyadicSample.lab (x' a) ω = UniformDyadicSample.lab (x' a) ω' ↔ _
      rw [← hα, h]
      simp only [inlInr_44, inrIff_6, ← hα, Fin.castSucc_le_castSucc_iff, he.mono.le_iff_le]
  · have h := he.abel (fun m => logUniv_2 (Y m) I j) (by simp [Y, logUnivEqZero])
    rw [succIdentity ⟨I', hI⟩ e he.mono he.zero (by rw [he.image]; exact hE)]
    simp only [hN, Y, Fin.snoc_castSucc] at h ⊢
    rw [← h, mul_sum]; exact sum_congr rfl fun k _ => by ring

theorem RealDepData.matrixDepLeLast (C : RealDepData ρ κ E) [Fintype ρ] [Fintype κ] [Fintype Ω] [Nonempty Ω]
    (R : SetoidCarrier_2 κ E Ω) (hC : InlVleftCondition C.φ j L) (he : CoeffCondition E n e) (hL : 0 < L) (hx : x'.IsNonnegativeFiltration)
    (hE : RenamingCondition_2 x' E) (hj : #I ≤ j) :
    ∃ γ : ℝ, (∀ β, C.matrixDep_2 (cMFieldProperties_7 R x' I j) β = C.matrixDep_2 R fun i => β i + γ) ∧
      L * submoduleRatFunc I j + ioiLogUniv x' I j ≤ γ ∧
      γ ≤ L * submoduleRatFunc I j + ioiLogUniv x' I j +
        e (Fin.last n) ^ 2 * Real.log (Fintype.card (MatrixAckData I)) / L := by
  obtain ⟨N, fr, hfr, hsum⟩ := tendstoGtLog_7 (κ := κ) he hx hE hj
  have := UniformDyadicSample.nonempty_of_isPushforward hj
  have : Nonempty (∀ k, Fin (N k)) := ⟨fr (Classical.arbitrary _)⟩
  have hN (k) : 0 < N k := Fin.pos_iff_nonempty.2 ⟨fr (Classical.arbitrary _) k⟩
  have differentiableOnEqExp (k) : 0 ≤ Real.log (N k) := Real.log_natCast_nonneg _
  have hValuationIdentityIdentity_2 : submoduleRatFunc I j = ∑ k, Real.log (N k) := by
    rw [submoduleRatFunc, Fintype.card_congr fr, Fintype.card_pi]
    push_cast [Fintype.card_fin]
    exact Real.log_prod fun k _ => Nat.cast_ne_zero.2 (hN k).ne'
  have hL' := hL.le
  refine ⟨∑ k, C.φ.g (rootIff_4 E (e k)) * Real.log (N k), fun β => ?_, ?_, ?_⟩
  · rw [← C.matrixDepIdentity ((Equiv.refl Ω).prodCongr fr.symm)
      (R' := fun q => (cMFieldProperties_7 R x' I j q).comap ((Equiv.refl Ω).prodCongr fr.symm))
      (fun _ _ _ => Iff.rfl)]
    refine C.matrixDepIdentity_2 R N hN _ (fun _ => inlMemRootIff _) (fun p ⟨ω, u⟩ ⟨ω', u'⟩ => ?_) β
    change R p ω ω' ∧ cMFieldProperties_5 (fun _ => x') I E j p (fr.symm u) (fr.symm u') ↔ _
    simp [hfr]
  · rw [hValuationIdentityIdentity_2, ← hsum, mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun k _ => by
      have := mul_le_mul_of_nonneg_right (hC.addLeRootIff he hL k).1 (differentiableOnEqExp k); linarith
  · have h1 : ∑ k, C.φ.g (rootIff_4 E (e k)) * Real.log (N k) ≤
        L * submoduleRatFunc I j + ioiLogUniv x' I j + (e (Fin.last n) * derivMemW j) ^ 2 / (4 * L) * submoduleRatFunc I j := by
      rw [hValuationIdentityIdentity_2, ← hsum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
      exact sum_le_sum fun k _ => by
        have := mul_le_mul_of_nonneg_right (hC.addLeRootIff he hL k).2 (differentiableOnEqExp k); linarith
    refine h1.trans ?_
    gcongr _ + ?_
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hL]
    nlinarith [mul_le_mul_of_nonneg_left (powLeLog_25 hj)
        (mul_nonneg (sq_nonneg (e (Fin.last n))) hL'),
      mul_nonneg (mul_nonneg (sq_nonneg (e (Fin.last n))) hL')
        (Real.log_natCast_nonneg (Fintype.card (MatrixAckData I)))]

end ArithmeticProofFramework.FlatRealization.ArbitraryCatTheory
