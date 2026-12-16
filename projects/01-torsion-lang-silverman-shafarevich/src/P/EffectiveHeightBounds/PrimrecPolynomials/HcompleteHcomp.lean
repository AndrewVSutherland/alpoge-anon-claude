module
public import P.EffectiveHeightBounds.PrimrecPolynomials.OthersZip
import P.EffectiveHeightBounds.PrimrecPolynomials.SupportToList
import P.EffectiveHeightBounds.PrimrecPolynomials.DependentEqn

noncomputable section

namespace Arithmetic.AbelianHeights

open MvPolynomial NatSumNatEquivNatOfNatEncodeTheory

open Encodable in
private theorem deltaFoldrEqTrue_2 (hcomplete : DeltaFoldrCondition) (x : ℕ × List othersInProof_2) :
    ∃ k : ℕ, deltaFoldr x.1 x.2 ((decode k).getD default) = true := by
  obtain ⟨c, hc⟩ := hcomplete x.1 x.2
  exact ⟨encode c, by simpa [encodek] using hc⟩

open Encodable in
private def decodeFind (hcomplete : DeltaFoldrCondition) (x : ℕ × List othersInProof_2) : othersInProof_3 :=
  (decode (Nat.find (deltaFoldrEqTrue_2 hcomplete x))).getD default

private theorem deltaFoldrEqTrue (hcomplete : DeltaFoldrCondition) (x : ℕ × List othersInProof_2) :
    deltaFoldr x.1 x.2 (decodeFind hcomplete x) = true :=
  Nat.find_spec (deltaFoldrEqTrue_2 hcomplete x)

open Encodable in
private theorem computableDecodeFind (hcomplete : DeltaFoldrCondition) (hcomp : ComputableDeltaFoldrCondition) :
    Computable (decodeFind hcomplete) := by
  have hpred : ComputablePred fun p : (ℕ × List othersInProof_2) × ℕ =>
      deltaFoldr p.1.1 p.1.2 ((decode p.2).getD default) = true :=
    ComputablePred.computable_iff.2 ⟨_, hcomp.1.comp (Computable.pair
      (Computable.fst.comp Computable.fst) (Computable.pair (Computable.snd.comp Computable.fst)
        (Computable.option_getD (Computable.decode.comp Computable.snd)
          (Computable.const default)))), rfl⟩
  exact Computable.option_getD (Computable.decode.comp (Computable.find hpred
    (deltaFoldrEqTrue_2 hcomplete))) (Computable.const default)

private def recMotive (f : ℕ → ℕ) (N : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun i acc => max acc (f i)) N

private theorem recMotiveBound (f : ℕ → ℕ) : ∀ {N i : ℕ}, i < N → f i ≤ recMotive f N
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | N + 1, i, h => by
    change f i ≤ max (recMotive f N) (f N)
    rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | rfl
    · exact (recMotiveBound f h).trans (le_max_left _ _)
    · exact le_max_right _ _

private theorem computableGtRecMotive {f : ℕ → ℕ → ℕ} {N : ℕ → ℕ} (hf : Computable₂ f)
    (hN : Computable N) : Computable fun s => recMotive (f s) (N s) :=
  Computable.nat_rec hN (Computable.const 0)
    ((Primrec.nat_max.to_comp.comp (Computable.snd.comp Computable.snd)
      (hf.comp Computable.fst (Computable.fst.comp Computable.snd))).to₂)

private def getDDefault (s i : ℕ) : ℕ × List othersInProof_2 := (rangeFlatMap s).getD i default

private theorem computableGetDDefault : Computable₂ getDDefault :=
  ((Primrec.list_getD default).comp (primrecInProof_20.comp Primrec.fst)
    Primrec.snd).to_comp.to₂

private def recMotiveDecodeFind (hcomplete : DeltaFoldrCondition) (s : ℕ) : ℕ :=
  recMotive (fun i => (decodeFind hcomplete (getDDefault s i)).1.length) (rangeFlatMap s).length

private def arithmeticAbelianHeights_227 (hcomplete : DeltaFoldrCondition) (s : ℕ) : ℕ :=
  recMotive (fun i => sizeSum (getDDefault s i).1 (decodeFind hcomplete (getDDefault s i)))
    (rangeFlatMap s).length + s + 1

private theorem computableHcomplete_2 (hcomplete : DeltaFoldrCondition)
    (hcomp : ComputableDeltaFoldrCondition) :
    Computable (recMotiveDecodeFind hcomplete) := by
  have hf : Computable₂ fun s i => (decodeFind hcomplete (getDDefault s i)).1.length :=
    (Computable.list_length.comp (Computable.fst.comp ((computableDecodeFind hcomplete hcomp).comp
      computableGetDDefault))).to₂
  have hN : Computable fun s => (rangeFlatMap s).length :=
    Computable.list_length.comp primrecInProof_20.to_comp
  exact computableGtRecMotive hf hN

private theorem computableHcomplete (hcomplete : DeltaFoldrCondition)
    (hcomp : ComputableDeltaFoldrCondition) :
    Computable (arithmeticAbelianHeights_227 hcomplete) := by
  have hf : Computable₂ fun s i =>
      sizeSum (getDDefault s i).1 (decodeFind hcomplete (getDDefault s i)) :=
    (hcomp.2.comp (Computable.pair (Computable.fst.comp computableGetDDefault)
      ((computableDecodeFind hcomplete hcomp).comp computableGetDDefault))).to₂
  have hN : Computable fun s => (rangeFlatMap s).length :=
    Computable.list_length.comp primrecInProof_20.to_comp
  have hmax := computableGtRecMotive hf hN
  exact Primrec.nat_add.to_comp.comp (Primrec.nat_add.to_comp.comp hmax Computable.id)
    (Computable.const 1)

private theorem hstInProof {α : Type} [Fintype α] [DecidableEq α] {V : DependentEqnMvPolynomialDependent α}
    {s t : ℕ} (h : V.CardEqnCondition s) (hst : s ≤ t) : V.CardEqnCondition t := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hst' : (s : ℤ) ≤ t := by exact_mod_cast hst
  exact ⟨h1.trans hst, fun i => ⟨(h2 i).1.trans hst, fun a => ((h2 i).2 a).trans hst'⟩,
    h3.trans hst, fun a => (h4 a).trans hst'⟩

private def ofFnRename {ι κ : Type} {n : ℕ} (eι : ι ≃ Fin n) {k : ℕ} (hCardEquiv : κ ≃ Fin k)
    (ρ : κ → MvPolynomial ι ℤ) : List othersInProof_2 :=
  List.ofFn fun j => supportToList_3 (rename eι (ρ (hCardEquiv.symm j)))

private theorem getEqRename {ι κ : Type} {n : ℕ} (eι : ι ≃ Fin n) {k : ℕ} (hCardEquiv : κ ≃ Fin k)
    (ρ : κ → MvPolynomial ι ℤ) (j : Fin (ofFnRename eι hCardEquiv ρ).length) :
    ((ofFnRename eι hCardEquiv ρ).get j).aevalIdentity_20 n =
      rename eι (ρ (hCardEquiv.symm (Fin.cast (by simp [ofFnRename]) j))) := by
  have := List.get_ofFn (fun j => supportToList_3 (rename eι (ρ (hCardEquiv.symm j)))) j
  rw [show (ofFnRename eι hCardEquiv ρ).get j = _ from this, aevalIdentityEqP_3]
  rfl

private theorem cardMembership_31 {ι κ : Type} [Fintype ι] [Fintype κ]
    (eι : ι ≃ Fin (Fintype.card ι)) (hCardEquiv : κ ≃ Fin (Fintype.card κ))
    (ρ : κ → MvPolynomial ι ℤ) {s : ℕ}
    (hρ : CardTotalDegreeCondition ρ s) : (Fintype.card ι, ofFnRename eι hCardEquiv ρ) ∈ rangeFlatMap s := by
  obtain ⟨hι, hκ, hdegImpl⟩ := hρ
  refine memFlatMapMemRangeMem hι (by simpa [ofFnRename] using hκ) ?_
  intro c hc
  obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hc
  refine supportOfFnMem _ fun d hd => ⟨fun i => ?_, ?_⟩
  · exact ((monomial_le_degreeOf i hd).trans (degreeOf_le_totalDegree _ _)).trans
      ((totalDegree_rename_le _ _).trans (hdegImpl _).1)
  · exact renameLePow eι.injective (hdegImpl _).2 d

private def arithmeticAbelianHeights_245 {α : Type} {L : ℕ} (d : α) (f : Fin L → α) (m : ℕ) (t : Fin m) : α :=
  if h : (t : ℕ) < L then f ⟨t, h⟩ else d

private theorem arithmeticAbelianHeightsEq_6 {α : Type} {L : ℕ} (d : α) (f : Fin L → α) {m : ℕ} (t : Fin m)
    (h : (t : ℕ) < L) : arithmeticAbelianHeights_245 d f m t = f ⟨t, h⟩ := by
  simp [arithmeticAbelianHeights_245, h]

private theorem dIdentity_24 {α : Type} {L : ℕ} (d : α) (f : Fin L → α) {m : ℕ}
    (t : Fin m)
    (h : ¬(t : ℕ) < L) : arithmeticAbelianHeights_245 d f m t = d := by
  simp [arithmeticAbelianHeights_245, h]

private theorem castLEIdentity_4 {α : Type} {L : ℕ} (d : α) (f : Fin L → α) {m : ℕ} (hLLeM : L ≤ m)
    (t : Fin L) : arithmeticAbelianHeights_245 d f m (Fin.castLE hLLeM t) = f t := by
  simp [arithmeticAbelianHeights_245]

public theorem hcompleteHcomp :
    ComputableConditionCondition_21 := by
  intro hcompleteHcomp_2 hcomplete hcomp
  refine ⟨recMotiveDecodeFind hcomplete, arithmeticAbelianHeights_227 hcomplete, computableHcomplete_2 hcomplete hcomp,
    computableHcomplete hcomplete hcomp, ?_⟩
  intro ι κ _ _ _ ρ s hρ
  set n := Fintype.card ι
  let eι : ι ≃ Fin n := Fintype.equivFin ι
  let hCardEquiv : κ ≃ Fin (Fintype.card κ) := Fintype.equivFin κ
  have hmem : (n, ofFnRename eι hCardEquiv ρ) ∈ rangeFlatMap s := cardMembership_31 eι hCardEquiv ρ hρ
  obtain ⟨i, hi, hgetImpl⟩ :
      ∃ i < (rangeFlatMap s).length, getDDefault s i = (n, ofFnRename eι hCardEquiv ρ) := by
    obtain ⟨i, hi, h⟩ := List.mem_iff_getElem.1 hmem
    exact ⟨i, hi, by rw [getDDefault, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
      Option.getD_some, h]⟩
  set c := decodeFind hcomplete (n, ofFnRename eι hCardEquiv ρ) with hc
  have hDeltaFoldrIdentity : deltaFoldr n (ofFnRename eι hCardEquiv ρ) c = true :=
    deltaFoldrEqTrue hcomplete (n, ofFnRename eι hCardEquiv ρ)
  have hlen : c.1.length ≤ recMotiveDecodeFind hcomplete s := by
    have := recMotiveBound (fun i => (decodeFind hcomplete (getDDefault s i)).1.length) hi
    simpa [recMotiveDecodeFind, hgetImpl] using this
  have hsize : sizeSum n c ≤ arithmeticAbelianHeights_227 hcomplete s := by
    have := recMotiveBound
      (fun i => sizeSum (getDDefault s i).1 (decodeFind hcomplete (getDDefault s i))) hi
    simp only [hgetImpl] at this
    rw [← hc] at this
    unfold arithmeticAbelianHeights_227
    omega
  have hcard : Fintype.card (Option ι) + 1 ≤ arithmeticAbelianHeights_227 hcomplete s + 1 := by
    have := hρ.1
    simp only [Fintype.card_option]
    unfold arithmeticAbelianHeights_227
    omega
  obtain ⟨V, lam, hV, hideal_2, hcover⟩ := hcompleteHcomp_2 n (ofFnRename eι hCardEquiv ρ) c hDeltaFoldrIdentity
  let E : Fin (n + 1) ≃ Option ι := finSuccEquivLast.trans (Equiv.optionCongr eι.symm)
  have hCastSuccIdentity_5 : ∀ l : Fin n, E (Fin.castSucc l) = some (eι.symm l) := fun l => by
    change Equiv.optionCongr eι.symm (finSuccEquivLast (Fin.castSucc l)) = _
    rw [finSuccEquivLast_castSucc]
    rfl
  have hCoeffBound_4 : E (Fin.last n) = none := by
    change Equiv.optionCongr eι.symm (finSuccEquivLast (Fin.last n)) = _
    rw [finSuccEquivLast_last]
    rfl
  have hSizeSumEqHsize : ((sizeSum n c : ℕ) : ℤ) ≤ arithmeticAbelianHeights_227 hcomplete s := by exact_mod_cast hsize
  refine ⟨arithmeticAbelianHeights_245 (DependentEqnMvPolynomialDependent.dependentEqn ι) (fun t => (V t).dependentToEmbedding_2 E) _,
    arithmeticAbelianHeights_245 0 (fun t l => lam t (eι l)) _, ?_, ?_, ?_⟩
  · intro t
    by_cases h : (t : ℕ) < c.1.length
    · rw [arithmeticAbelianHeightsEq_6 _ _ _ h, arithmeticAbelianHeightsEq_6 _ _ _ h]
      obtain ⟨h1, h2, h3⟩ := hV ⟨t, h⟩
      exact ⟨(V _).dependentToEmbedding E h1,
        hstInProof ((V _).cardCongrTotalDegreeRenameLe E h2) hsize, fun l => (h3 _).trans hSizeSumEqHsize⟩
    · rw [dIdentity_24 _ _ _ h, dIdentity_24 _ _ _ h]
      refine ⟨DependentEqnMvPolynomialDependent.dependentEqn_4 ι,
        DependentEqnMvPolynomialDependent.dependentEqn_3 ι ?_, fun l => by simp⟩
      simpa using hcard
  · intro t j
    by_cases h : (t : ℕ) < c.1.length
    · rw [arithmeticAbelianHeightsEq_6 _ _ _ h]
      have hj := hideal_2 ⟨t, h⟩ (Fin.cast (by simp [ofFnRename]) (hCardEquiv j))
      have hAevalIdentity_4 := (V ⟨t, h⟩).renameMemIdeal E hj
      have aevalEqEvalEval : rename E ((V ⟨t, h⟩).Δ * rename Fin.castSucc
          (((ofFnRename eι hCardEquiv ρ).get (Fin.cast (by simp [ofFnRename]) (hCardEquiv j))).aevalIdentity_20 n)) =
          ((V ⟨t, h⟩).dependentToEmbedding_2 E).Δ * rename some (ρ j) := by
        rw [getEqRename, map_mul]
        congr 1
        rw [rename_rename, rename_rename]
        simp only [Fin.cast_cast, Fin.cast_eq_self, Equiv.symm_apply_apply]
        have hfunImpl : (⇑E ∘ Fin.castSucc) ∘ ⇑eι = some := by
          funext l
          simp [hCastSuccIdentity_5, eι]
        rw [hfunImpl]
      rwa [aevalEqEvalEval] at hAevalIdentity_4
    · rw [dIdentity_24 _ _ _ h]
      simp [DependentEqnMvPolynomialDependent.dependentEqn]
  · intro K _ _ x hx
    have hx' : ∀ j : Fin (ofFnRename eι hCardEquiv ρ).length,
        aeval (x ∘ eι.symm) (((ofFnRename eι hCardEquiv ρ).get j).aevalIdentity_20 n) = 0 := by
      intro j
      rw [getEqRename, aeval_rename]
      have : (x ∘ eι.symm) ∘ eι = x := by funext l; simp
      rw [this]
      exact hx _
    obtain ⟨t₀, h1, h2⟩ := hcover K (x ∘ eι.symm) hx'
    have hptImpl : (fun o : Option ι => o.elim (∑ l, ((lam t₀ (eι l) : ℤ) : K) * x l) x) ∘ E =
        Fin.lastCases (∑ l, (lam t₀ l : K) * (x ∘ eι.symm) l) (x ∘ eι.symm) := by
      funext i
      refine Fin.lastCases ?_ (fun i => ?_) i
      · simp only [Function.comp_apply, hCoeffBound_4, Option.elim_none, Fin.lastCases_last]
        rw [← Equiv.sum_comp eι.symm]
        simp
      · simp [hCastSuccIdentity_5]
    refine ⟨Fin.castLE hlen t₀, ?_, ?_⟩
    · rw [castLEIdentity_4 _ _ hlen, castLEIdentity_4 _ _ hlen]
      rintro ⟨_, hi⟩
      obtain ⟨y, hy, rfl⟩ := Finset.mem_map.1 hi
      have := (V t₀).eqnEqRename E ⟨y, hy⟩
      simp only [Equiv.coe_toEmbedding] at this ⊢
      rw [this, aeval_rename, hptImpl]
      exact h1 _
    · rw [castLEIdentity_4 _ _ hlen, castLEIdentity_4 _ _ hlen]
      change aeval _ (rename E (V t₀).Δ) ≠ 0
      rw [aeval_rename, hptImpl]
      exact h2

end Arithmetic.AbelianHeights
