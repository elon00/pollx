import LeanVerify.Invariants
namespace LeanVerify
theorem pollx_reentrancy_blocked (st : ContractState) (amt val : Nat)
    (hLock : st.locked != 1) : pollxMint st amt val = none := by
  simp [pollxMint, hLock]

theorem pollx_underpaid_rejected (st : ContractState) (amt val : Nat)
    (hUnder : val < amt * pollxUnitCostWei) : pollxMint st amt val = none := by
  unfold pollxMint
  simp [Nat.not_le_of_lt hUnder]

theorem pollx_zero_owner_rejected (st : ContractState) :
    pollxAcceptOwner st 0 = none := by
  simp [pollxAcceptOwner]
end LeanVerify
