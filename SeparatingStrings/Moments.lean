import SeparatingStrings.Certificate
import SeparatingStrings.Translation

namespace SeparatingStrings

theorem separated_moments : SeparatedMoments 64 := by
  intro n N hn hN _hNn A B hAn hBn hne hA hB
  have hne' := diffSupport_nonempty hne
  let r := (diffSupport A B).min' hne'
  have hr : r ∈ diffSupport A B := Finset.min'_mem _ _
  have hmin : ∀ a ∈ diffSupport A B, r ≤ a := fun _ ha => Finset.min'_le _ _ ha
  have hmax : ∀ a ∈ diffSupport A B, a ≤ n := by
    intro a ha
    rcases Finset.mem_union.mp ha with hab | hba
    · exact (Finset.mem_Icc.mp (hAn (Finset.mem_sdiff.mp hab).1)).2
    · exact (Finset.mem_Icc.mp (hBn (Finset.mem_sdiff.mp hba).1)).2
  obtain ⟨p,hzero,hdegree,htail⟩ := sparse_certificate hn hN (shiftSupport A B r)
    (fun _ ht => shiftSupport_le hmax ht) (shiftSupport_bin_card hN hA hB hmin)
  obtain ⟨m,hm,hD⟩ := exists_ne_moment_of_certificate hr hmin hmax p hzero htail
  exact ⟨m,(Nat.cast_le.mpr hm).trans hdegree, sub_ne_zero.mpr hD⟩

#print axioms separated_moments

end SeparatingStrings
