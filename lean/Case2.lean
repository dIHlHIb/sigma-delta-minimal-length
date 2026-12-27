import Design
namespace Sigma.Design
set_option maxHeartbeats 6000000
theorem base2 : basics 2 := by unfold basics;decide +kernel
theorem bounds2false : window 2 false := by unfold window;decide +kernel
theorem bounds2true : window 2 true := by unfold window;decide +kernel
end Sigma.Design
