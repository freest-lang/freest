-- `!!` is the list-indexing operator, a single token, so `!!Int` is not
-- `!(!Int)`. Write `!(!Int)` or `! !Int` for a channel that sends a channel.

type SendSend = !!Int

main : ()
main = ()
