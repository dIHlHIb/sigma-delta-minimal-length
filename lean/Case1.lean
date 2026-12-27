import Design
namespace Sigma.Design
set_option maxHeartbeats 6000000
theorem base1 : basics 1 := by unfold basics;decide +kernel
theorem bounds1false : window 1 false := by unfold window;decide +kernel
theorem bounds1true : window 1 true := by unfold window;decide +kernel
end Sigma.Design
